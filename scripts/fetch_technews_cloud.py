#!/usr/bin/env python3
"""
Cloud-safe TechNews (科技新報) article & verified image fetcher + audit gates.

Why this exists:
- In cloud automation environments, Instagram (@technewsinside) returns HTTP 429
  for unauthenticated requests, forcing fallback to technews.tw.
- TechNews RSS feeds (https://technews.tw/feed/) contain zero image tags/URLs.
- This script guarantees every daily/weekly "AI整理的資訊" TechNews section has
  verified, high-value images:
  1. Fetches recent articles via RSS with automatic fallback to WordPress REST API
     and lookback-window widening if too few articles exist.
  2. Parses each article HTML for `<div class="indent">` in-article data charts,
     `og:image`, `twitter:image`, and JSON-LD `image` fields.
  3. Prefers real in-article charts/infographics over generic stock photos
     (Shutterstock, Unsplash, etc.) and walks candidates until one passes
     no-Referer `GoogleImageProxy` HTTP 200 verification.
  4. Provides `--min-images`, `--verify-html`, and `--verify-doc` fail-loud gates
     so an image-less daily report can never be silently published again.

Uses Python 3 standard library only (zero third-party pip dependencies).
"""

from __future__ import annotations

import argparse
import datetime
import email.utils
import html as html_lib
import io
import json
import os
import re
import shutil
import ssl
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from pathlib import Path
from typing import Any

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

TAIPEI_TZ = datetime.timezone(datetime.timedelta(hours=8))
BROWSER_UA = (
    "Mozilla/5.0 (X11; Linux x86_64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
GOOGLE_IMAGE_PROXY_UA = (
    "Mozilla/5.0 (Windows NT 5.1; rv:11.0) "
    "Gecko Firefox/11.0 (via ggpht.com GoogleImageProxy)"
)
DEFAULT_FEEDS = [
    "https://technews.tw/feed/",
    "https://finance.technews.tw/feed/",
    "https://infosecu.technews.tw/feed/",
]
POPULAR_PAGES = [
    "https://technews.tw/",
    "https://finance.technews.tw/",
]
AI_ZH_KEYWORDS = (
    "人工智慧",
    "生成式",
    "大型語言模型",
    "機器學習",
    "深度學習",
    "神經網路",
    "語言模型",
    "AI 晶片",
    "AI 伺服器",
    "AI 搜尋",
    "AI 代理",
    "智慧代理",
    "AI 算力",
    "開源 AI",
)
AI_EN_RE = re.compile(
    r"(?<![A-Za-z0-9])"
    r"(?:AI|AIGC|AGI|LLMs?|GPT(?:-[\w.]+)?|ChatGPT|OpenAI|Anthropic|Claude|Gemini|"
    r"DeepSeek|Mistral|Llama|Copilot|Perplexity|Hugging\s*Face|NPU|TPU|Blackwell|"
    r"Rubin|H200|B200|GB200|CUDA|Agentic|Machine\s+Learning|Deep\s+Learning)"
    r"(?![A-Za-z0-9])",
    re.IGNORECASE,
)
WP_API_ENDPOINTS = [
    "https://finance.technews.tw/wp-json/wp/v2/posts?per_page=15&_embed",
    "https://technews.tw/wp-json/wp/v2/posts?per_page=15&_embed",
]
STOCK_KEYWORDS = (
    "shutterstock",
    "unsplash",
    "pixabay",
    "istockphoto",
    "gettyimages",
    "depositphotos",
    "dreamstime",
    "123rf",
)
IMAGE_EXT_RE = re.compile(r"\.(?:jpe?g|png|webp)(?:\?.*)?$", re.IGNORECASE)
TINY_THUMB_RE = re.compile(
    r"-(?:150x150|100x100|80x80|64x64|48x48)\.(?:jpe?g|png|webp)(?:\?.*)?$",
    re.IGNORECASE,
)


def _normalize_img_url(url: str) -> str:
    url = (url or "").strip()
    if not url:
        return ""
    if url.startswith("//"):
        url = "https:" + url
    return url


def _normalize_article_url(url: str) -> str:
    """Canonicalize a TechNews article URL for deduplication across feeds and widgets."""
    raw = (url or "").strip()
    if not raw:
        return ""
    parsed = urllib.parse.urlparse(raw)
    scheme = (parsed.scheme or "https").lower()
    netloc = parsed.netloc.lower()
    path = parsed.path.rstrip("/") + "/"
    return urllib.parse.urlunparse((scheme, netloc, path, "", "", ""))


def is_ai_article(item: dict[str, Any]) -> bool:
    """Return True if an article's categories, title, or snippet match AI-related terms."""
    categories = item.get("categories") or []
    for cat in categories:
        cat_str = str(cat or "")
        if any(kw in cat_str for kw in AI_ZH_KEYWORDS) or AI_EN_RE.search(cat_str):
            return True
    text = f"{item.get('title') or ''} {item.get('snippet') or ''}"
    if any(kw in text for kw in AI_ZH_KEYWORDS):
        return True
    return bool(AI_EN_RE.search(text))


def _is_valid_technews_upload(url: str) -> bool:
    return (
        url.startswith("https://img.technews.tw/wp-content/uploads/")
        and bool(IMAGE_EXT_RE.search(url))
        and not TINY_THUMB_RE.search(url)
    )


OUTLOOK_SAFE_FORMATS = ("jpeg", "png", "gif")
_FORMAT_TO_EXT = {
    "jpeg": ".jpg",
    "png": ".png",
    "gif": ".gif",
}


def _is_webp_url(url: str) -> bool:
    parsed = urllib.parse.urlparse((url or "").strip())
    return parsed.path.lower().endswith(".webp")


def detect_image_format(data: bytes) -> str | None:
    """Detect actual image format from magic bytes (jpeg, png, gif, webp, or None)."""
    if len(data) >= 3 and data[:3] == b"\xff\xd8\xff":
        return "jpeg"
    if len(data) >= 8 and data[:8] == b"\x89PNG\r\n\x1a\n":
        return "png"
    if len(data) >= 6 and data[:6] in (b"GIF87a", b"GIF89a"):
        return "gif"
    if len(data) >= 12 and data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "webp"
    return None


def save_outlook_safe_image(data: bytes, dest_stem: Path) -> Path:
    """Save image bytes in an Outlook-safe format (JPEG/PNG/GIF), converting WebP via Pillow."""
    dest_stem.parent.mkdir(parents=True, exist_ok=True)
    fmt = detect_image_format(data)
    if fmt in OUTLOOK_SAFE_FORMATS:
        out_path = dest_stem.with_suffix(_FORMAT_TO_EXT[fmt])
        out_path.write_bytes(data)
        return out_path

    try:
        from PIL import Image  # type: ignore[import-not-found]
    except ImportError as exc:
        if fmt == "webp":
            raise ValueError("WebP image requires Pillow to convert for Outlook compatibility") from exc
        raise ValueError(f"Unsupported image format ({fmt or 'unknown'}) and Pillow is unavailable") from exc

    with Image.open(io.BytesIO(data)) as img:
        if img.mode in ("RGBA", "LA") or (img.mode == "P" and "transparency" in img.info):
            bg = Image.new("RGB", img.size, (255, 255, 255))
            rgba = img.convert("RGBA")
            bg.paste(rgba, mask=rgba.split()[-1])
            rgb = bg
        else:
            rgb = img.convert("RGB")
        out_path = dest_stem.with_suffix(".jpg")
        rgb.save(out_path, format="JPEG", quality=88)
        return out_path


def _pick_largest_from_srcset(srcset: str) -> str:
    best_url = ""
    best_w = -1
    for part in srcset.split(","):
        tokens = part.strip().split()
        if not tokens:
            continue
        url = _normalize_img_url(tokens[0])
        width = 0
        if len(tokens) > 1 and tokens[1].endswith("w"):
            try:
                width = int(tokens[1][:-1])
            except ValueError:
                width = 0
        if width >= best_w:
            best_w = width
            best_url = url
    return best_url


class TechNewsArticleParser(HTMLParser):
    """Extract og:image, twitter:image, JSON-LD images, <div class='indent'> charts, and body text."""

    def __init__(self) -> None:
        super().__init__()
        self.og_image: str | None = None
        self.twitter_image: str | None = None
        self.og_title: str | None = None
        self.published_time: str | None = None
        self.jsonld_images: list[str] = []
        self.body_images: list[str] = []
        self.body_paragraphs: list[str] = []
        self._in_indent = False
        self._indent_depth = 0
        self._in_body_p = False
        self._body_p_buf: list[str] = []
        self._skip_depth = 0
        self._in_jsonld = False
        self._jsonld_buf: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag = tag.lower()
        attr_map = {k.lower(): (v or "") for k, v in attrs}

        if tag == "meta":
            prop = attr_map.get("property", "").lower()
            name = attr_map.get("name", "").lower()
            content = _normalize_img_url(attr_map.get("content", ""))
            if prop == "og:image" and content and not self.og_image:
                self.og_image = content
            elif name == "twitter:image" and content and not self.twitter_image:
                self.twitter_image = content
            elif prop == "og:title" and attr_map.get("content") and not self.og_title:
                self.og_title = html_lib.unescape(attr_map["content"].strip())
            elif prop == "article:published_time" and attr_map.get("content") and not self.published_time:
                self.published_time = attr_map["content"].strip()

        if tag in ("script", "style"):
            self._skip_depth += 1
            if tag == "script" and attr_map.get("type", "").lower() == "application/ld+json":
                self._in_jsonld = True
                self._jsonld_buf = []

        if tag == "div":
            classes = attr_map.get("class", "").split()
            if not self._in_indent and "indent" in classes:
                self._in_indent = True
                self._indent_depth = 1
            elif self._in_indent:
                self._indent_depth += 1

        if self._in_indent and tag == "p" and self._skip_depth == 0:
            self._in_body_p = True
            self._body_p_buf = []

        if self._in_indent and tag == "img":
            candidates = [
                _normalize_img_url(attr_map.get("data-lazy-src", "")),
                _normalize_img_url(attr_map.get("data-src", "")),
                _normalize_img_url(attr_map.get("src", "")),
                _pick_largest_from_srcset(attr_map.get("srcset", "")),
            ]
            for src in candidates:
                if _is_valid_technews_upload(src) and src not in self.body_images:
                    self.body_images.append(src)
                    break

    def handle_data(self, data: str) -> None:
        if self._in_jsonld:
            self._jsonld_buf.append(data)
        elif self._in_body_p and self._skip_depth == 0:
            self._body_p_buf.append(data)

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()
        if tag in ("script", "style") and self._skip_depth > 0:
            self._skip_depth -= 1
            if tag == "script" and self._in_jsonld:
                self._in_jsonld = False
                raw = "".join(self._jsonld_buf).strip()
                self._extract_jsonld_images(raw)
                self._jsonld_buf = []
        if tag == "p" and self._in_body_p:
            self._in_body_p = False
            text = re.sub(r"\s+", " ", html_lib.unescape("".join(self._body_p_buf))).strip()
            self._body_p_buf = []
            if text:
                self.body_paragraphs.append(text)
        if self._in_indent and tag == "div":
            self._indent_depth -= 1
            if self._indent_depth <= 0:
                self._in_indent = False
                if self._in_body_p:
                    text = re.sub(r"\s+", " ", html_lib.unescape("".join(self._body_p_buf))).strip()
                    if text:
                        self.body_paragraphs.append(text)
                    self._in_body_p = False
                    self._body_p_buf = []

    def _extract_jsonld_images(self, raw: str) -> None:
        if not raw:
            return
        try:
            obj = json.loads(raw)
        except Exception:
            return
        self._walk_jsonld(obj)

    def _walk_jsonld(self, node: Any) -> None:
        if isinstance(node, list):
            for item in node:
                self._walk_jsonld(item)
        elif isinstance(node, dict):
            if not self.published_time and isinstance(node.get("datePublished"), str):
                dp = node["datePublished"].strip()
                if dp:
                    self.published_time = dp
            img = node.get("image")
            if isinstance(img, str):
                u = _normalize_img_url(img)
                if u.startswith("https://") and u not in self.jsonld_images:
                    self.jsonld_images.append(u)
            elif isinstance(img, dict) and isinstance(img.get("url"), str):
                u = _normalize_img_url(img["url"])
                if u.startswith("https://") and u not in self.jsonld_images:
                    self.jsonld_images.append(u)
            elif isinstance(img, list):
                for el in img:
                    if isinstance(el, str):
                        u = _normalize_img_url(el)
                        if u.startswith("https://") and u not in self.jsonld_images:
                            self.jsonld_images.append(u)
                    elif isinstance(el, dict) and isinstance(el.get("url"), str):
                        u = _normalize_img_url(el["url"])
                        if u.startswith("https://") and u not in self.jsonld_images:
                            self.jsonld_images.append(u)
            for v in node.values():
                if isinstance(v, (dict, list)):
                    self._walk_jsonld(v)


def fetch_bytes(
    url: str,
    user_agent: str = BROWSER_UA,
    timeout: int = 15,
    retries: int = 2,
) -> tuple[int, str, bytes]:
    last_exc: Exception | None = None
    ctx = ssl.create_default_context()
    for attempt in range(retries + 1):
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": user_agent,
                "Accept-Language": "zh-TW,zh;q=0.9,en;q=0.8",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
                return resp.status, resp.headers.get("Content-Type", ""), resp.read()
        except Exception as exc:
            last_exc = exc
            if attempt < retries:
                time.sleep(0.8 * (attempt + 1))
    assert last_exc is not None
    raise last_exc


def verify_image_url(url: str, timeout: int = 12) -> dict[str, Any]:
    """Verify image is publicly fetchable without Referer by GoogleImageProxy."""
    if not url:
        return {"ok": False, "error": "empty url"}
    try:
        status, content_type, data = fetch_bytes(
            url, user_agent=GOOGLE_IMAGE_PROXY_UA, timeout=timeout, retries=1
        )
        ok = status == 200 and content_type.lower().startswith("image/") and len(data) > 1024
        return {
            "ok": ok,
            "status": status,
            "content_type": content_type,
            "bytes": len(data),
        }
    except Exception as exc:
        return {"ok": False, "error": f"{type(exc).__name__}: {exc}"}


def is_stock_image(url: str) -> bool:
    lower = (url or "").lower()
    return any(k in lower for k in STOCK_KEYWORDS)


def extract_upload_ym(url: str) -> tuple[int, int] | None:
    m = re.search(r"/wp-content/uploads/(\d{4})/(\d{2})/", url or "")
    if not m:
        return None
    return int(m.group(1)), int(m.group(2))


def build_image_candidates(
    og_image: str | None,
    body_images: list[str],
    article_url: str,
    twitter_image: str | None = None,
    jsonld_images: list[str] | None = None,
    wp_featured_image: str | None = None,
    prefer_chart: bool = True,
    prefer_outlook_safe: bool = True,
) -> list[tuple[str, str]]:
    """Return ordered (url, reason) candidates prioritizing real charts over stock."""
    article_ym_match = re.search(r"/(\d{4})/(\d{2})/", article_url or "")
    article_ym = (
        (int(article_ym_match.group(1)), int(article_ym_match.group(2)))
        if article_ym_match
        else None
    )

    non_stock_body = [u for u in body_images if not is_stock_image(u)]
    ordered: list[tuple[str, str]] = []
    seen: set[str] = set()

    def add(url: str | None, reason: str) -> None:
        if url and url not in seen:
            seen.add(url)
            ordered.append((url, reason))

    if prefer_chart and non_stock_body:
        if og_image and is_stock_image(og_image):
            for u in non_stock_body:
                add(u, "body_chart_replacing_stock_og")
        elif article_ym:
            fresh = [u for u in non_stock_body if extract_upload_ym(u) == article_ym]
            for u in fresh:
                add(u, "body_chart_same_month")
        elif not og_image:
            for u in non_stock_body:
                add(u, "body_chart_no_og")

    add(og_image, "og_image")
    add(twitter_image, "twitter_image")
    add(wp_featured_image, "wp_featured_media")
    for u in jsonld_images or []:
        add(u, "jsonld_image")
    for u in body_images:
        add(u, "body_fallback")

    if prefer_outlook_safe:
        ordered.sort(key=lambda pair: 1 if _is_webp_url(pair[0]) else 0)

    return ordered


def choose_best_image(
    og_image: str | None,
    body_images: list[str],
    article_url: str,
    prefer_chart: bool = True,
) -> tuple[str | None, str]:
    """Backwards-compatible helper returning the top-ranked (url, reason)."""
    candidates = build_image_candidates(
        og_image=og_image,
        body_images=body_images,
        article_url=article_url,
        prefer_chart=prefer_chart,
    )
    return candidates[0] if candidates else (None, "none")


def parse_rss_feeds(feeds: list[str], hours: float, max_candidates: int) -> list[dict[str, Any]]:
    now_utc = datetime.datetime.now(datetime.timezone.utc)
    cutoff = now_utc - datetime.timedelta(hours=hours)
    seen: set[str] = set()
    items: list[dict[str, Any]] = []

    for feed_url in feeds:
        try:
            _, _, raw = fetch_bytes(feed_url, timeout=15)
            root = ET.fromstring(raw)
        except Exception as exc:
            print(f"[warn] Failed to fetch feed {feed_url}: {exc}", file=sys.stderr)
            continue

        for item in root.findall(".//item"):
            link = (item.findtext("link") or "").strip()
            if not link or link in seen:
                continue
            title = html_lib.unescape((item.findtext("title") or "").strip())
            pub_raw = (item.findtext("pubDate") or "").strip()
            pub_dt: datetime.datetime | None = None
            if pub_raw:
                try:
                    pub_dt = email.utils.parsedate_to_datetime(pub_raw)
                    if pub_dt.tzinfo is None:
                        pub_dt = pub_dt.replace(tzinfo=datetime.timezone.utc)
                except Exception:
                    pub_dt = None

            if pub_dt and pub_dt < cutoff:
                continue

            desc_raw = item.findtext("description") or ""
            snippet = re.sub(r"<[^>]+>", "", html_lib.unescape(desc_raw)).strip()
            categories = [
                (c.text or "").strip() for c in item.findall("category") if (c.text or "").strip()
            ]
            seen.add(link)
            items.append(
                {
                    "title": title,
                    "url": link,
                    "published_utc": pub_dt.astimezone(datetime.timezone.utc).isoformat()
                    if pub_dt
                    else None,
                    "published_taipei": pub_dt.astimezone(TAIPEI_TZ).strftime("%Y-%m-%d %H:%M")
                    if pub_dt
                    else None,
                    "categories": categories,
                    "snippet": snippet,
                    "wp_featured_image": None,
                    "_sort_ts": pub_dt.timestamp() if pub_dt else 0.0,
                }
            )

    items.sort(key=lambda x: x["_sort_ts"], reverse=True)
    for it in items:
        it.pop("_sort_ts", None)
    return items[:max_candidates]


def fetch_wp_api_fallback(
    endpoints: list[str], hours: float, max_candidates: int
) -> list[dict[str, Any]]:
    """Fallback article discovery via WordPress REST API with embedded media."""
    now_utc = datetime.datetime.now(datetime.timezone.utc)
    cutoff = now_utc - datetime.timedelta(hours=hours)
    seen: set[str] = set()
    items: list[dict[str, Any]] = []

    for api_url in endpoints:
        try:
            _, _, raw = fetch_bytes(api_url, timeout=12, retries=1)
            posts = json.loads(raw.decode("utf-8", errors="ignore"))
        except Exception as exc:
            print(f"[warn] WP API fallback failed for {api_url}: {exc}", file=sys.stderr)
            continue

        if not isinstance(posts, list):
            continue

        for post in posts:
            link = (post.get("link") or "").strip()
            if not link or link in seen:
                continue
            pub_gmt = (post.get("date_gmt") or "").strip()
            pub_dt: datetime.datetime | None = None
            if pub_gmt:
                try:
                    pub_dt = datetime.datetime.fromisoformat(pub_gmt).replace(
                        tzinfo=datetime.timezone.utc
                    )
                except ValueError:
                    pub_dt = None
            if pub_dt and pub_dt < cutoff:
                continue

            title = re.sub(
                r"<[^>]+>", "", html_lib.unescape(post.get("title", {}).get("rendered", ""))
            ).strip()
            excerpt = re.sub(
                r"<[^>]+>", "", html_lib.unescape(post.get("excerpt", {}).get("rendered", ""))
            ).strip()
            featured = None
            media_list = post.get("_embedded", {}).get("wp:featuredmedia", [])
            if isinstance(media_list, list) and media_list and isinstance(media_list[0], dict):
                featured = _normalize_img_url(media_list[0].get("source_url", "")) or None

            seen.add(link)
            items.append(
                {
                    "title": title,
                    "url": link,
                    "published_utc": pub_dt.isoformat() if pub_dt else None,
                    "published_taipei": pub_dt.astimezone(TAIPEI_TZ).strftime("%Y-%m-%d %H:%M")
                    if pub_dt
                    else None,
                    "categories": [],
                    "snippet": excerpt,
                    "wp_featured_image": featured,
                    "_sort_ts": pub_dt.timestamp() if pub_dt else 0.0,
                }
            )

    items.sort(key=lambda x: x["_sort_ts"], reverse=True)
    for it in items:
        it.pop("_sort_ts", None)
    return items[:max_candidates]


class TechNewsPopularParser(HTMLParser):
    """Extract ordered most-viewed article links from TechNews #pop-widget-viewed-* lists."""

    def __init__(self) -> None:
        super().__init__()
        self.items: list[dict[str, str]] = []
        self._in_ul = False
        self._ul_depth = 0
        self._in_link = False
        self._current_href = ""
        self._current_title = ""
        self._in_pop_title = False
        self._pop_title_buf: list[str] = []
        self._link_text_buf: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        tag = tag.lower()
        attr_map = {k.lower(): (v or "") for k, v in attrs}

        if tag == "ul":
            ul_id = attr_map.get("id", "")
            if not self._in_ul and ul_id.startswith("pop-widget-viewed"):
                self._in_ul = True
                self._ul_depth = 1
            elif self._in_ul:
                self._ul_depth += 1
            return

        if not self._in_ul:
            return

        if tag == "a":
            href = attr_map.get("href", "").strip()
            parsed = urllib.parse.urlparse(href)
            if parsed.scheme in ("http", "https") and parsed.netloc.lower().endswith("technews.tw"):
                self._in_link = True
                self._current_href = href
                self._current_title = html_lib.unescape(attr_map.get("title", "")).strip()
                self._pop_title_buf = []
                self._link_text_buf = []
        elif self._in_link and tag == "span":
            classes = attr_map.get("class", "").split()
            if "pop-title" in classes:
                self._in_pop_title = True

    def handle_data(self, data: str) -> None:
        if self._in_ul and self._in_link:
            self._link_text_buf.append(data)
            if self._in_pop_title:
                self._pop_title_buf.append(data)

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()
        if not self._in_ul:
            return
        if tag == "span" and self._in_pop_title:
            self._in_pop_title = False
        elif tag == "a" and self._in_link:
            title = (
                self._current_title
                or html_lib.unescape("".join(self._pop_title_buf)).strip()
                or html_lib.unescape("".join(self._link_text_buf)).strip()
            )
            if self._current_href:
                self.items.append({"title": title, "url": self._current_href})
            self._in_link = False
            self._in_pop_title = False
            self._current_href = ""
            self._current_title = ""
            self._pop_title_buf = []
            self._link_text_buf = []
        elif tag == "ul":
            self._ul_depth -= 1
            if self._ul_depth <= 0:
                self._in_ul = False


def fetch_popular_articles(
    pages: list[str] | None = None,
    max_candidates: int = 20,
    fetcher=fetch_bytes,
) -> list[dict[str, Any]]:
    """Fetch TechNews most-viewed (本週熱門) articles from sidebar popular widgets."""
    target_pages = POPULAR_PAGES if pages is None else pages
    seen: set[str] = set()
    items: list[dict[str, Any]] = []
    rank = 0

    for page_url in target_pages:
        try:
            _, _, raw = fetcher(page_url, timeout=15)
            html_text = raw.decode("utf-8", errors="ignore")
        except Exception as exc:
            print(f"[warn] Failed to fetch popular page {page_url}: {exc}", file=sys.stderr)
            continue

        parser = TechNewsPopularParser()
        parser.feed(html_text)
        for entry in parser.items:
            norm = _normalize_article_url(entry["url"])
            if not norm or norm in seen:
                continue
            seen.add(norm)
            rank += 1
            items.append(
                {
                    "title": entry["title"],
                    "url": entry["url"],
                    "published_utc": None,
                    "published_taipei": None,
                    "categories": [],
                    "snippet": "",
                    "wp_featured_image": None,
                    "popular_rank": rank,
                }
            )
            if len(items) >= max_candidates:
                return items
    return items


def _parse_iso_datetime(raw: str) -> datetime.datetime | None:
    text = (raw or "").strip()
    if not text:
        return None
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        dt = datetime.datetime.fromisoformat(text)
    except ValueError:
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=datetime.timezone.utc)
    return dt


def discover_articles(
    hours: float,
    limit: int,
    min_images: int,
    selection_mode: str = "ai_then_popular",
) -> list[dict[str, Any]]:
    """Fetch articles from RSS, prioritizing AI news + most-viewed backfill by default."""
    windows = [hours]
    for wider in (48.0, 72.0, 168.0):
        if wider > hours:
            windows.append(wider)

    if selection_mode == "latest":
        candidates: list[dict[str, Any]] = []
        target = max(limit, min_images)
        for w in windows:
            candidates = parse_rss_feeds(DEFAULT_FEEDS, hours=w, max_candidates=target)
            if len(candidates) >= min_images:
                out = candidates[:limit]
                for it in out:
                    it["is_ai"] = is_ai_article(it)
                    it["selection_reason"] = "latest"
                return out
            if w == hours:
                print(
                    f"[warn] RSS returned only {len(candidates)} articles in {w}h; trying wider window/fallback",
                    file=sys.stderr,
                )
        wp_items = fetch_wp_api_fallback(WP_API_ENDPOINTS, hours=max(hours, 72.0), max_candidates=limit)
        out = wp_items[:limit] if len(wp_items) > len(candidates) else candidates[:limit]
        for it in out:
            it["is_ai"] = is_ai_article(it)
            it["selection_reason"] = "latest"
        return out

    # Default: ai_then_popular
    pool_size = max(limit * 10, 120)
    target = max(limit, min_images)
    selected: list[dict[str, Any]] = []
    seen: set[str] = set()

    def try_add(item: dict[str, Any], reason: str, ai_flag: bool | None = None) -> bool:
        if len(selected) >= limit:
            return False
        norm = _normalize_article_url(item.get("url") or "")
        if not norm or norm in seen:
            return False
        seen.add(norm)
        enriched_item = dict(item)
        enriched_item["is_ai"] = is_ai_article(item) if ai_flag is None else ai_flag
        enriched_item["selection_reason"] = reason
        selected.append(enriched_item)
        return True

    initial_rss = parse_rss_feeds(DEFAULT_FEEDS, hours=hours, max_candidates=pool_size)

    # Tier 1: Recent AI-related articles from initial window (newest first)
    non_ai_initial: list[dict[str, Any]] = []
    for it in initial_rss:
        if is_ai_article(it):
            try_add(it, "ai_recent", ai_flag=True)
            if len(selected) >= limit:
                return selected
        else:
            non_ai_initial.append(it)

    # Tier 2: Most-viewed / popular articles backfill
    if len(selected) < limit:
        popular_items = fetch_popular_articles(max_candidates=max(limit * 2, 20))
        for p in popular_items:
            try_add(p, "popular_most_viewed")
            if len(selected) >= limit:
                return selected

    # Tier 3: Remaining non-AI recent RSS articles from initial window
    if len(selected) < limit:
        for it in non_ai_initial:
            try_add(it, "recent_non_ai_fallback", ai_flag=False)
            if len(selected) >= limit:
                return selected

    # Tier 4: Wider RSS windows (AI first, then non-AI) and WP API fallback
    if len(selected) < target:
        for w in windows[1:]:
            wider_rss = parse_rss_feeds(DEFAULT_FEEDS, hours=w, max_candidates=pool_size)
            wider_non_ai: list[dict[str, Any]] = []
            for it in wider_rss:
                if is_ai_article(it):
                    try_add(it, "wider_window_fallback", ai_flag=True)
                    if len(selected) >= limit:
                        return selected
                else:
                    wider_non_ai.append(it)
            for it in wider_non_ai:
                try_add(it, "wider_window_fallback", ai_flag=False)
                if len(selected) >= limit:
                    return selected

    if len(selected) < target:
        wp_items = fetch_wp_api_fallback(
            WP_API_ENDPOINTS, hours=max(hours, 72.0), max_candidates=max(limit * 2, 20)
        )
        wp_non_ai: list[dict[str, Any]] = []
        for it in wp_items:
            if is_ai_article(it):
                try_add(it, "wp_api_fallback", ai_flag=True)
                if len(selected) >= limit:
                    return selected
            else:
                wp_non_ai.append(it)
        for it in wp_non_ai:
            try_add(it, "wp_api_fallback", ai_flag=False)
            if len(selected) >= limit:
                return selected

    return selected


def enrich_article(
    item: dict[str, Any],
    prefer_chart: bool = True,
    verify: bool = True,
    download_dir: Path | None = None,
    idx: int = 1,
    verifier=verify_image_url,
) -> dict[str, Any]:
    url = item["url"]
    wp_featured = item.get("wp_featured_image")
    parser = TechNewsArticleParser()
    fetch_error: str | None = None

    try:
        _, _, raw = fetch_bytes(url, timeout=15)
        html_text = raw.decode("utf-8", errors="ignore")
        parser.feed(html_text)
    except Exception as exc:
        fetch_error = f"{type(exc).__name__}: {exc}"

    if not item.get("title") and parser.og_title:
        item["title"] = parser.og_title

    if not item.get("published_taipei") and parser.published_time:
        pub_dt = _parse_iso_datetime(parser.published_time)
        if pub_dt is not None:
            item["published_utc"] = pub_dt.astimezone(datetime.timezone.utc).isoformat()
            item["published_taipei"] = pub_dt.astimezone(TAIPEI_TZ).strftime("%Y-%m-%d %H:%M")

    candidates = build_image_candidates(
        og_image=parser.og_image,
        body_images=parser.body_images,
        article_url=url,
        twitter_image=parser.twitter_image,
        jsonld_images=parser.jsonld_images,
        wp_featured_image=wp_featured,
        prefer_chart=prefer_chart,
    )

    primary: str | None = None
    source_reason = "fetch_error" if fetch_error and not candidates else "none"
    verification: dict[str, Any] = {"ok": False}

    if verify:
        for cand_url, cand_reason in candidates:
            ver = verifier(cand_url)
            if ver.get("ok"):
                primary = cand_url
                source_reason = cand_reason
                verification = ver
                break
        if not primary and candidates:
            primary, source_reason = candidates[0]
    elif candidates:
        primary, source_reason = candidates[0]

    local_path: str | None = None
    cid_name: str | None = None
    if download_dir and primary and (not verify or verification.get("ok")):
        download_dir.mkdir(parents=True, exist_ok=True)
        dest_stem = download_dir / f"technews_{idx:02d}"
        try:
            _, _, img_bytes = fetch_bytes(primary, user_agent=GOOGLE_IMAGE_PROXY_UA, timeout=15)
            saved_path = save_outlook_safe_image(img_bytes, dest_stem)
            local_path = str(saved_path)
            cid_name = saved_path.name
        except Exception as exc:
            print(f"[warn] Download failed for {primary}: {exc}", file=sys.stderr)

    body_excerpt = "\n".join(parser.body_paragraphs)[:1200].strip()

    result = {
        **{k: v for k, v in item.items() if k != "wp_featured_image"},
        "og_image": parser.og_image,
        "body_images": parser.body_images,
        "body_excerpt": body_excerpt,
        "primary_image": primary,
        "image_source": source_reason,
        "image_verified": bool(verification.get("ok")) if verify else None,
        "image_meta": verification if verify else None,
        "local_image_path": local_path,
        "cid_name": cid_name,
    }
    if fetch_error:
        result["error"] = fetch_error
    return result


IMG_SRC_RE = re.compile(
    r'(<img\b[^>]*?\bsrc=["\'])([^"\']+)(["\'])',
    re.IGNORECASE,
)


def rewrite_html_images_to_cid(
    html_path: Path,
    cid_dir: Path,
    out_path: Path | None = None,
    min_images: int = 0,
    downloader=fetch_bytes,
) -> tuple[bool, dict[str, Any]]:
    """Download external <img> URLs as Outlook-safe inline CID files and rewrite HTML src."""
    content = html_path.read_text(encoding="utf-8", errors="ignore")
    cid_dir.mkdir(parents=True, exist_ok=True)

    url_to_cid: dict[str, str] = {}
    cid_files: list[str] = []
    failed_urls: list[dict[str, Any]] = []
    idx = 0

    def replace_match(match: re.Match[str]) -> str:
        nonlocal idx
        prefix, raw_src, suffix = match.group(1), match.group(2), match.group(3)
        src = html_lib.unescape(raw_src).strip()
        if not (src.startswith("https://") or src.startswith("http://")):
            return match.group(0)

        if src in url_to_cid:
            return f"{prefix}cid:{url_to_cid[src]}{suffix}"

        next_idx = idx + 1
        data: bytes | None = None
        last_err: str | None = None
        for ua in (GOOGLE_IMAGE_PROXY_UA, BROWSER_UA):
            try:
                status, _ct, body = downloader(src, user_agent=ua, timeout=15)
                if status == 200 and len(body) > 1024:
                    data = body
                    break
                last_err = f"status={status}, bytes={len(body)}"
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"

        if data is None:
            failed_urls.append({"url": src, "error": last_err or "download failed"})
            return match.group(0)

        try:
            saved_path = save_outlook_safe_image(data, cid_dir / f"technews_{next_idx:02d}")
        except Exception as exc:
            failed_urls.append({"url": src, "error": f"save failed: {type(exc).__name__}: {exc}"})
            return match.group(0)

        idx = next_idx
        url_to_cid[src] = saved_path.name
        cid_files.append(str(saved_path))
        return f"{prefix}cid:{saved_path.name}{suffix}"

    rewritten = IMG_SRC_RE.sub(replace_match, content)
    remaining_srcs = [m.group(2) for m in IMG_SRC_RE.finditer(rewritten)]
    remaining_external = [
        u for u in remaining_srcs if u.startswith("https://") or u.startswith("http://")
    ]
    cid_srcs = [u for u in remaining_srcs if u.startswith("cid:")]
    embedded_count = len(cid_files)

    target_path = out_path or html_path
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = target_path.with_name(f"{target_path.name}.tmp")
    tmp.write_text(rewritten, encoding="utf-8", newline="\n")
    os.replace(tmp, target_path)

    ok = (
        not failed_urls
        and len(remaining_external) == 0
        and len(cid_srcs) >= min_images
        and embedded_count >= min_images
    )
    return ok, {
        "output_html": str(target_path),
        "cid_dir": str(cid_dir),
        "embedded_count": embedded_count,
        "cid_files": cid_files,
        "failed_urls": failed_urls,
        "remaining_external_imgs": len(remaining_external),
        "min_images_required": min_images,
        "passed": ok,
    }


def verify_html_report(
    html_path: Path,
    min_images: int,
    check_urls: bool = True,
    verifier=verify_image_url,
    require_cid: bool = False,
    cid_dir: Path | None = None,
) -> tuple[bool, dict[str, Any]]:
    """Audit a generated email HTML file to guarantee TechNews images are embedded & valid."""
    if cid_dir is not None:
        require_cid = True

    content = html_path.read_text(encoding="utf-8", errors="ignore")
    img_srcs = re.findall(r'<img\b[^>]*\bsrc=["\']([^"\']+)["\']', content, re.IGNORECASE)
    external_imgs = [u for u in img_srcs if u.startswith("https://") or u.startswith("http://")]
    cid_imgs = [u for u in img_srcs if u.startswith("cid:")]

    verified = 0
    broken: list[dict[str, Any]] = []
    disallowed_external_imgs: list[str] = []
    missing_cid_files: list[str] = []
    unsupported_cid_files: list[dict[str, Any]] = []

    if require_cid:
        disallowed_external_imgs = list(external_imgs)
        if cid_dir is not None:
            for ref in cid_imgs:
                cid_name = ref[4:].strip()
                candidate = cid_dir / cid_name
                if not cid_name or not candidate.is_file():
                    missing_cid_files.append(cid_name or ref)
                    continue
                data = candidate.read_bytes()
                fmt = detect_image_format(data)
                if len(data) <= 1024 or fmt not in OUTLOOK_SAFE_FORMATS:
                    unsupported_cid_files.append(
                        {"file": cid_name, "bytes": len(data), "format": fmt}
                    )
        ok = (
            len(cid_imgs) >= min_images
            and not disallowed_external_imgs
            and not missing_cid_files
            and not unsupported_cid_files
        )
    else:
        if check_urls:
            for u in external_imgs:
                res = verifier(u)
                if res.get("ok"):
                    verified += 1
                else:
                    broken.append({"url": u, "result": res})
        else:
            verified = len(external_imgs)
        total_valid = verified + len(cid_imgs)
        ok = total_valid >= min_images and not broken

    return ok, {
        "file": str(html_path),
        "total_img_tags": len(img_srcs),
        "external_imgs": len(external_imgs),
        "cid_imgs": len(cid_imgs),
        "verified_external_imgs": verified,
        "broken_imgs": broken,
        "require_cid": require_cid,
        "disallowed_external_imgs": disallowed_external_imgs,
        "missing_cid_files": missing_cid_files,
        "unsupported_cid_files": unsupported_cid_files,
        "min_images_required": min_images,
        "passed": ok,
    }


def verify_gdoc_report(doc_id: str, min_images: int) -> tuple[bool, dict[str, Any]]:
    """Audit a Google Doc via gdocs CLI to guarantee inline images are embedded."""
    raw = subprocess.check_output(
        ["gdocs", "readonly", "list-images", doc_id, "--json"], text=True
    )
    images = json.loads(raw)
    count = len(images) if isinstance(images, list) else 0
    ok = count >= min_images
    return ok, {
        "doc_id": doc_id,
        "embedded_image_count": count,
        "min_images_required": min_images,
        "passed": ok,
    }


def render_html_snippet(articles: list[dict[str, Any]], use_cid: bool = False) -> str:
    parts = ['<ul style="margin:6px 0 12px 0; padding-left:20px;">']
    for art in articles:
        title = html_lib.escape(art.get("title") or "")
        url = html_lib.escape(art.get("url") or "")
        pub = html_lib.escape(art.get("published_taipei") or "")
        img_html = ""
        if use_cid:
            cid_name = art.get("cid_name")
            if cid_name:
                cid_escaped = html_lib.escape(cid_name)
                img_html = (
                    f'<div style="margin:8px 0 6px 0;">'
                    f'<img src="cid:{cid_escaped}" width="480" alt="{title}" '
                    f'style="max-width:480px; width:100%; height:auto; '
                    f'border:1px solid #e0e0e0; border-radius:6px; display:block;" />'
                    f"</div>"
                )
        else:
            img = art.get("primary_image")
            if img and art.get("image_verified", True):
                img_escaped = html_lib.escape(img)
                img_html = (
                    f'<div style="margin:8px 0 6px 0;">'
                    f'<img src="{img_escaped}" width="480" alt="{title}" '
                    f'style="max-width:480px; width:100%; height:auto; '
                    f'border:1px solid #e0e0e0; border-radius:6px; display:block;" />'
                    f"</div>"
                )
        backfill_tag = "｜熱門瀏覽補強" if art.get("selection_reason") == "popular_most_viewed" else ""
        parts.append(
            f'<li style="margin-bottom:12px;">'
            f'<strong><a href="{url}" style="color:#1a73e8; text-decoration:none;">{title}</a></strong>'
            f'<br><span style="font-size:11px; color:#5f6368;">發布時間：{pub}（Asia/Taipei）｜來源：TechNews 科技新報{backfill_tag}</span>'
            f"{img_html}</li>"
        )
    parts.append("</ul>")
    return "\n".join(parts)


DEFAULT_GH_REPO = "lincipolo-rgb/technews-daily-cache"
FALLBACK_GH_REPOS = (
    "lincipolo-rgb/technews-daily-cache",
    "lincipolo-rgb/investment-war-room",
)
DEFAULT_GH_CACHE_BRANCH = "technews-cache"
DEFAULT_GH_WORKFLOW = "prefetch-technews-daily.yml"
DEFAULT_GH_ARTIFACT = "technews-daily-bundle"


def _parse_taipei_timestamp(raw: str | None) -> datetime.datetime | None:
    if not raw:
        return None
    s = raw.strip()
    # Handle "2026-12-23 08:40:12 +08:00" or ISO formats
    for fmt in ("%Y-%m-%d %H:%M:%S %z", "%Y-%m-%d %H:%M %z"):
        try:
            return datetime.datetime.strptime(s, fmt)
        except ValueError:
            pass
    return _parse_iso_datetime(s)


def _is_cache_fresh(payload: dict[str, Any], max_age_hours: float) -> bool:
    ts = _parse_taipei_timestamp(payload.get("fetched_at_taipei"))
    if ts is None:
        return False
    age_hours = (datetime.datetime.now(datetime.timezone.utc) - ts.astimezone(datetime.timezone.utc)).total_seconds() / 3600.0
    return age_hours <= max_age_hours


def _extract_latest_from_tarball(tar_bytes: bytes, dest_latest_dir: Path) -> bool:
    """Extract the `latest/` subtree from a GitHub repo tarball into dest_latest_dir."""
    import tarfile

    try:
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:*") as tf:
            extracted = False
            for member in tf.getmembers():
                if not member.isfile():
                    continue
                parts = Path(member.name).parts
                if "latest" not in parts:
                    continue
                rel_parts = parts[parts.index("latest") + 1 :]
                if not rel_parts or any(p in ("..", "") for p in rel_parts):
                    continue
                target = dest_latest_dir.joinpath(*rel_parts)
                target.parent.mkdir(parents=True, exist_ok=True)
                fobj = tf.extractfile(member)
                if fobj is None:
                    continue
                target.write_bytes(fobj.read())
                extracted = True
            return extracted and (dest_latest_dir / "technews.json").is_file()
    except Exception:
        return False


def _fetch_gh_cache_bundle(
    repo: str,
    branch: str,
    workflow: str,
    dest_latest_dir: Path,
) -> bool:
    """Download latest/ bundle from GitHub cache branch (git, gh api tarball, clone, artifact)."""
    import tarfile

    dest_latest_dir.parent.mkdir(parents=True, exist_ok=True)
    if dest_latest_dir.exists():
        shutil.rmtree(dest_latest_dir)

    git_env = {**os.environ, "GIT_TERMINAL_PROMPT": "0"}

    # 1. If inside a git repo whose origin matches `repo`, fetch & archive directly.
    try:
        origin_url = subprocess.check_output(
            ["git", "remote", "get-url", "origin"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if repo.lower() in origin_url.lower():
            fetch_res = subprocess.run(
                ["git", "fetch", "--depth=1", "origin", branch],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=git_env,
                timeout=60,
            )
            if fetch_res.returncode == 0:
                archive_bytes = subprocess.check_output(
                    ["git", "archive", "--format=tar", "FETCH_HEAD", "latest"],
                    stderr=subprocess.DEVNULL,
                    timeout=60,
                )
                with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:") as tf:
                    tf.extractall(path=dest_latest_dir.parent)
                if (dest_latest_dir / "technews.json").is_file():
                    return True
    except Exception:
        pass

    # 2. Prefer gh api tarball: works reliably via GitHub plugin proxy on remote sandboxes
    #    for both public repos and project-attached private repos without git auth setup.
    try:
        if dest_latest_dir.exists():
            shutil.rmtree(dest_latest_dir)
        tar_res = subprocess.run(
            ["gh", "api", f"repos/{repo}/tarball/{branch}"],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            timeout=90,
        )
        if tar_res.returncode == 0 and tar_res.stdout:
            if _extract_latest_from_tarball(tar_res.stdout, dest_latest_dir):
                return True
    except Exception:
        pass

    # 3. Fallback: shallow single-branch clone via HTTPS (works unauthenticated on public repos).
    try:
        if dest_latest_dir.exists():
            shutil.rmtree(dest_latest_dir)
        with tempfile.TemporaryDirectory() as clone_tmp:
            clone_dir = Path(clone_tmp) / "cache"
            clone_res = subprocess.run(
                [
                    "git",
                    "clone",
                    "--depth=1",
                    "--branch",
                    branch,
                    "--single-branch",
                    f"https://github.com/{repo}.git",
                    str(clone_dir),
                ],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=git_env,
                timeout=90,
            )
            if clone_res.returncode == 0 and (clone_dir / "latest" / "technews.json").is_file():
                shutil.copytree(clone_dir / "latest", dest_latest_dir)
                return True
    except Exception:
        pass

    # 4. Final fallback: gh run download latest successful workflow artifact.
    try:
        if dest_latest_dir.exists():
            shutil.rmtree(dest_latest_dir)
        run_id = subprocess.check_output(
            [
                "gh",
                "run",
                "list",
                "-R",
                repo,
                "-w",
                workflow,
                "-s",
                "success",
                "-L",
                "1",
                "--json",
                "databaseId",
                "--jq",
                ".[0].databaseId",
            ],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=30,
        ).strip()
        if run_id and run_id != "null":
            dest_latest_dir.mkdir(parents=True, exist_ok=True)
            dl_res = subprocess.run(
                [
                    "gh",
                    "run",
                    "download",
                    run_id,
                    "-R",
                    repo,
                    "-n",
                    DEFAULT_GH_ARTIFACT,
                    "-D",
                    str(dest_latest_dir),
                ],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=90,
            )
            if dl_res.returncode == 0 and (dest_latest_dir / "technews.json").is_file():
                return True
    except Exception:
        pass

    return False


def _trigger_and_wait_gh_workflow(repo: str, workflow: str, timeout_sec: int = 90) -> bool:
    """Trigger GitHub Actions prefetch workflow and poll briefly until completed."""
    try:
        started_at = datetime.datetime.now(datetime.timezone.utc)
        trig = subprocess.run(
            ["gh", "workflow", "run", workflow, "-R", repo],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
        if trig.returncode != 0:
            return False
        deadline = time.monotonic() + timeout_sec
        while time.monotonic() < deadline:
            time.sleep(5)
            raw = subprocess.check_output(
                [
                    "gh",
                    "run",
                    "list",
                    "-R",
                    repo,
                    "-w",
                    workflow,
                    "-L",
                    "3",
                    "--json",
                    "status,conclusion,createdAt",
                ],
                text=True,
                stderr=subprocess.DEVNULL,
                timeout=30,
            )
            runs = json.loads(raw)
            for run in runs:
                created = _parse_iso_datetime(run.get("createdAt"))
                if created and created < started_at - datetime.timedelta(seconds=5):
                    continue
                if run.get("status") == "completed":
                    return run.get("conclusion") == "success"
    except Exception:
        return False
    return False


def _load_single_gh_cache(
    repo: str,
    branch: str,
    download_dir: Path | None,
    min_images: int,
    max_age_hours: float,
    trigger_if_stale: bool,
    workflow: str,
) -> tuple[bool, dict[str, Any], bool]:
    """Try loading cache from a single GitHub repo. Returns (ok, payload, fetched_any)."""
    with tempfile.TemporaryDirectory() as tmp:
        latest_dir = Path(tmp) / "latest"
        fetched = _fetch_gh_cache_bundle(repo, branch, workflow, latest_dir)
        payload: dict[str, Any] = {}
        if fetched:
            try:
                payload = json.loads((latest_dir / "technews.json").read_text(encoding="utf-8"))
            except Exception as exc:
                print(f"[warn] Failed to parse cached technews.json from {repo}: {exc}", file=sys.stderr)
                fetched = False

        stale = not fetched or not _is_cache_fresh(payload, max_age_hours=max_age_hours)
        if stale and trigger_if_stale:
            print(
                f"[info] GitHub cache missing/stale; triggering {workflow} on {repo}...",
                file=sys.stderr,
            )
            if _trigger_and_wait_gh_workflow(repo, workflow, timeout_sec=90):
                fetched = _fetch_gh_cache_bundle(repo, branch, workflow, latest_dir)
                if fetched:
                    try:
                        payload = json.loads((latest_dir / "technews.json").read_text(encoding="utf-8"))
                    except Exception:
                        fetched = False

        if not fetched or not isinstance(payload, dict):
            return (
                False,
                {
                    "cache_source": f"github:{repo}@{branch}",
                    "error": "Failed to fetch TechNews bundle from GitHub cache",
                    "count": 0,
                    "verified_image_count": 0,
                    "articles": [],
                },
                False,
            )

        articles = payload.get("articles")
        if not isinstance(articles, list):
            articles = []
            payload["articles"] = articles

        valid_local_count = 0
        invalid_cid_files: list[str] = []
        cid_src_dir = latest_dir / "cid"
        if download_dir is not None:
            download_dir.mkdir(parents=True, exist_ok=True)
            for art in articles:
                cid_name = (art.get("cid_name") or "").strip()
                if not cid_name:
                    continue
                src_file = cid_src_dir / cid_name
                if not src_file.is_file():
                    invalid_cid_files.append(f"missing:{cid_name}")
                    art["local_image_path"] = None
                    continue
                data = src_file.read_bytes()
                fmt = detect_image_format(data)
                if len(data) <= 1024 or fmt not in OUTLOOK_SAFE_FORMATS:
                    invalid_cid_files.append(f"invalid:{cid_name}:{fmt}:{len(data)}")
                    art["local_image_path"] = None
                    continue
                dst_file = download_dir / cid_name
                dst_file.write_bytes(data)
                art["local_image_path"] = str(dst_file)
                valid_local_count += 1

        verified_count = int(payload.get("verified_image_count") or 0)
        payload["cache_source"] = f"github:{repo}@{branch}"
        if invalid_cid_files:
            payload["invalid_cid_files"] = invalid_cid_files

        ok = verified_count >= min_images
        if download_dir is not None:
            ok = ok and valid_local_count >= min_images and not invalid_cid_files
        return ok, payload, True


def load_from_gh_cache(
    repo: str = DEFAULT_GH_REPO,
    branch: str = DEFAULT_GH_CACHE_BRANCH,
    download_dir: Path | None = None,
    min_images: int = 10,
    max_age_hours: float = 36.0,
    trigger_if_stale: bool = False,
    workflow: str = DEFAULT_GH_WORKFLOW,
) -> tuple[bool, dict[str, Any]]:
    """Load pre-fetched TechNews JSON + Outlook-safe CID images from GitHub cache.

    When using the default repo, tries the public cache repo first and automatically
    falls back to the private backup repo if the primary bundle is unavailable.
    """
    repos_to_try = list(FALLBACK_GH_REPOS) if repo == DEFAULT_GH_REPO else [repo]
    last_payload: dict[str, Any] = {
        "cache_source": f"github:{repo}@{branch}",
        "error": "Failed to fetch TechNews bundle from GitHub cache",
        "count": 0,
        "verified_image_count": 0,
        "articles": [],
    }
    first_failure: dict[str, Any] | None = None
    for candidate_repo in repos_to_try:
        ok, payload, fetched_any = _load_single_gh_cache(
            repo=candidate_repo,
            branch=branch,
            download_dir=download_dir,
            min_images=min_images,
            max_age_hours=max_age_hours,
            trigger_if_stale=trigger_if_stale,
            workflow=workflow,
        )
        if ok:
            return True, payload
        last_payload = payload
        if fetched_any and first_failure is None:
            first_failure = payload
    return False, (first_failure if first_failure is not None else last_payload)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Fetch TechNews articles with verified images & audit Google Docs/Gmail output."
    )
    ap.add_argument(
        "--hours",
        type=float,
        default=24.0,
        help="Lookback window in hours for RSS feeds (default: 24, use 168 for weekly).",
    )
    ap.add_argument(
        "--limit",
        type=int,
        default=10,
        help="Maximum number of articles to return (default: 10).",
    )
    ap.add_argument(
        "--selection-mode",
        choices=("ai_then_popular", "latest"),
        default="ai_then_popular",
        help="Article selection strategy (default: ai_then_popular).",
    )
    ap.add_argument(
        "--min-images",
        type=int,
        default=0,
        help="Fail with exit code 2 if fewer than N verified images are produced/found.",
    )
    ap.add_argument(
        "--urls",
        nargs="*",
        help="Explicit TechNews article URLs to inspect instead of querying RSS feeds.",
    )
    ap.add_argument(
        "--from-gh-cache",
        action="store_true",
        help="Load pre-fetched TechNews JSON + CID images from GitHub cache branch (no direct TechNews HTTP).",
    )
    ap.add_argument(
        "--gh-repo",
        type=str,
        default=DEFAULT_GH_REPO,
        help=f"GitHub owner/repo hosting the TechNews cache (default: {DEFAULT_GH_REPO}).",
    )
    ap.add_argument(
        "--gh-cache-branch",
        type=str,
        default=DEFAULT_GH_CACHE_BRANCH,
        help=f"GitHub orphan branch name for pre-fetched cache (default: {DEFAULT_GH_CACHE_BRANCH}).",
    )
    ap.add_argument(
        "--max-cache-age-hours",
        type=float,
        default=36.0,
        help="Maximum acceptable cache age in hours before considering it stale (default: 36).",
    )
    ap.add_argument(
        "--trigger-gh-cache-if-stale",
        action="store_true",
        help="Trigger prefetch-technews-daily.yml via gh CLI and wait if GitHub cache is missing/stale.",
    )
    ap.add_argument(
        "--no-gh-fallback",
        action="store_true",
        help="Disable automatic fallback to GitHub cache when live fetching yields too few verified images.",
    )
    ap.add_argument(
        "--verify-html",
        type=Path,
        default=None,
        help="Audit an HTML email file instead of fetching; requires >= --min-images (default 5).",
    )
    ap.add_argument(
        "--require-cid",
        action="store_true",
        help="With --verify-html, reject external http(s) <img> URLs and require cid: inline images.",
    )
    ap.add_argument(
        "--cid-dir",
        type=Path,
        default=None,
        help="Directory for inline CID image files (used with --rewrite-html-cid or --verify-html).",
    )
    ap.add_argument(
        "--rewrite-html-cid",
        type=Path,
        default=None,
        help="Download external <img> URLs in an HTML email into --cid-dir and rewrite src to cid:.",
    )
    ap.add_argument(
        "--verify-doc",
        type=str,
        default=None,
        help="Audit a Google Doc ID via gdocs CLI; requires >= --min-images (default 5).",
    )
    ap.add_argument(
        "--no-prefer-chart",
        action="store_true",
        help="Always prefer og:image over in-article data charts.",
    )
    ap.add_argument(
        "--no-verify",
        action="store_true",
        help="Skip GoogleImageProxy HTTP verification of image URLs.",
    )
    ap.add_argument(
        "--download-dir",
        type=Path,
        default=None,
        help="Optional directory to download verified Outlook-safe images locally.",
    )
    ap.add_argument(
        "--inline-cid",
        action="store_true",
        help="With --format html and --download-dir, emit src=\"cid:<filename>\" tags for Outlook.",
    )
    ap.add_argument(
        "--format",
        choices=("json", "html"),
        default="json",
        help="Output format (default: json).",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional file path to write output.",
    )
    args = ap.parse_args(argv)

    def _emit_payload(payload_obj: dict[str, Any]) -> None:
        articles_list = payload_obj.get("articles") or []
        vcount = int(payload_obj.get("verified_image_count") or 0)
        output_text = (
            render_html_snippet(articles_list, use_cid=args.inline_cid)
            if args.format == "html"
            else json.dumps(payload_obj, ensure_ascii=False, indent=2)
        )
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            tmp = args.out.with_name(f"{args.out.name}.tmp")
            tmp.write_text(output_text, encoding="utf-8", newline="\n")
            os.replace(tmp, args.out)
            print(f"Wrote {len(articles_list)} articles ({vcount} verified images) to {args.out}")
        else:
            print(output_text)

    if args.rewrite_html_cid:
        if not args.cid_dir:
            print("[error] --rewrite-html-cid requires --cid-dir", file=sys.stderr)
            return 2
        req_min = args.min_images if args.min_images > 0 else 0
        ok, report = rewrite_html_images_to_cid(
            args.rewrite_html_cid,
            cid_dir=args.cid_dir,
            out_path=args.out,
            min_images=req_min,
        )
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0 if ok else 2

    if args.verify_html:
        req_min = args.min_images if args.min_images > 0 else 5
        ok, report = verify_html_report(
            args.verify_html,
            min_images=req_min,
            check_urls=not args.no_verify,
            require_cid=args.require_cid,
            cid_dir=args.cid_dir,
        )
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0 if ok else 2

    if args.verify_doc:
        req_min = args.min_images if args.min_images > 0 else 5
        ok, report = verify_gdoc_report(args.verify_doc, min_images=req_min)
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0 if ok else 2

    if args.inline_cid and args.format == "html" and not args.download_dir:
        print("[error] --inline-cid with --format html requires --download-dir", file=sys.stderr)
        return 2

    if args.from_gh_cache:
        ok, cache_payload = load_from_gh_cache(
            repo=args.gh_repo,
            branch=args.gh_cache_branch,
            download_dir=args.download_dir,
            min_images=args.min_images,
            max_age_hours=args.max_cache_age_hours,
            trigger_if_stale=args.trigger_gh_cache_if_stale,
        )
        _emit_payload(cache_payload)
        if not ok:
            print(
                f"[error] GitHub cache check failed (verified={cache_payload.get('verified_image_count')}, min={args.min_images})",
                file=sys.stderr,
            )
            return 2
        return 0

    if args.urls:
        candidates = [{"title": "", "url": u, "published_taipei": None} for u in args.urls]
    else:
        candidates = discover_articles(
            hours=args.hours,
            limit=args.limit,
            min_images=max(args.min_images, 5),
            selection_mode=args.selection_mode,
        )

    enriched = [
        enrich_article(
            item,
            prefer_chart=not args.no_prefer_chart,
            verify=not args.no_verify,
            download_dir=args.download_dir,
            idx=i,
        )
        for i, item in enumerate(candidates, start=1)
    ]

    verified_count = sum(
        1 for a in enriched if (a.get("image_verified") if not args.no_verify else a.get("primary_image"))
    )

    if (
        not args.urls
        and not args.no_gh_fallback
        and verified_count < max(args.min_images, 1)
    ):
        print(
            f"[warn] Live TechNews fetch returned only {verified_count} verified images (< {max(args.min_images, 1)}); trying GitHub cache fallback ({args.gh_repo}@{args.gh_cache_branch})...",
            file=sys.stderr,
        )
        ok_cache, cache_payload = load_from_gh_cache(
            repo=args.gh_repo,
            branch=args.gh_cache_branch,
            download_dir=args.download_dir,
            min_images=args.min_images,
            max_age_hours=args.max_cache_age_hours,
            trigger_if_stale=args.trigger_gh_cache_if_stale,
        )
        if ok_cache:
            _emit_payload(cache_payload)
            return 0
        print("[warn] GitHub cache fallback did not meet requirements.", file=sys.stderr)

    ai_count = sum(1 for a in enriched if a.get("is_ai") is True)
    popular_backfill_count = sum(
        1 for a in enriched if a.get("selection_reason") == "popular_most_viewed"
    )
    fallback_count = sum(
        1
        for a in enriched
        if a.get("selection_reason")
        in ("recent_non_ai_fallback", "wider_window_fallback", "wp_api_fallback")
    )
    payload = {
        "fetched_at_taipei": datetime.datetime.now(TAIPEI_TZ).strftime("%Y-%m-%d %H:%M:%S +08:00"),
        "selection_mode": "explicit_urls" if args.urls else args.selection_mode,
        "count": len(enriched),
        "verified_image_count": verified_count,
        "ai_count": ai_count,
        "popular_backfill_count": popular_backfill_count,
        "fallback_count": fallback_count,
        "articles": enriched,
    }

    _emit_payload(payload)

    if args.min_images > 0 and verified_count < args.min_images:
        print(
            f"[error] Verified image count ({verified_count}) < required --min-images ({args.min_images})",
            file=sys.stderr,
        )
        return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
