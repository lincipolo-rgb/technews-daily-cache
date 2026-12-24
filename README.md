# technews-daily-cache

Public daily prefetch cache of [TechNews 科技新報](https://technews.tw/) AI-first headlines and Outlook-safe JPEG/PNG inline CID images for cloud report automations.

- **Scope:** Public TechNews RSS/article metadata and verified images only (no private or personal data).
- **Schedule:** GitHub Actions runs daily at `07:17` (`23:17 UTC`) and `08:13` (`00:13 UTC`) Asia/Taipei to beat UTC midnight cron queues well ahead of `09:00` Taipei.
- **Output branch:** `technews-cache` (single-commit orphan branch):
  - `latest/technews.json` — 10 AI-first (+ most-viewed backfill) articles with `body_excerpt`, verified `primary_image`, and `cid_name`.
  - `latest/cid/technews_01.jpg..10.*` — Outlook-safe JPEG/PNG/GIF images.
  - `latest/cid_snippet.html` — Ready-to-use inline CID HTML snippet.
