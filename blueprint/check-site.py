#!/usr/bin/env python3
"""Check generated HTML targets, linked assets and native section lookups offline."""

import argparse
from html.parser import HTMLParser
import json
from pathlib import Path
import re
from urllib.parse import parse_qs, unquote, urljoin, urlparse


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.base = None
        self.ids = set()
        self.links = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        if not attrs:
            return
        if tag == "base":
            if self.base is None:
                for key, value in attrs:
                    if key == "href":
                        self.base = value
                        break
            return
        http_equiv = None
        content = None
        for key, value in attrs:
            if key == "id" and value is not None:
                self.ids.add(value)
            elif key == "name" and tag == "a" and value is not None:
                self.ids.add(value)
            elif (key == "href" or key == "src") and value:
                self.links.append(value)
            elif tag == "meta":
                if key == "http-equiv":
                    http_equiv = value
                elif key == "content":
                    content = value
        if tag == "meta" and http_equiv and http_equiv.lower() == "refresh" and content:
            match = re.fullmatch(r"\s*\d+(?:\.\d+)?\s*;\s*url\s*=\s*(.*?)\s*",
                                 content, re.IGNORECASE)
            if match:
                self.links.append(match[1].strip("\"'"))


def check(site, base_path="/", max_total_bytes=None, max_html_bytes=None):
    site = Path(site).resolve()
    if not (site / "index.html").is_file():
        return ["missing site index.html"], {}
    base_path = "/" + base_path.strip("/") + "/" if base_path.strip("/") else "/"
    origin = "https://blueprint.invalid"
    site_url = origin + base_path
    all_files = sorted(p for p in site.rglob("*") if p.is_file())
    file_sizes = [(p.stat().st_size, p.relative_to(site).as_posix()) for p in all_files]
    total_bytes = sum(size for size, _ in file_sizes)
    max_file_bytes, max_file = max(file_sizes, default=(0, ""))
    html_sizes = [(size, rel) for size, rel in file_sizes if rel.endswith(".html")]
    max_html_size, max_html = max(html_sizes, default=(0, ""))
    pages = {p.relative_to(site).as_posix(): Page(p.read_text(encoding="utf-8"))
             for p in all_files if p.suffix == ".html"}
    xref_path = site / "xref.json"
    xrefs = json.loads(xref_path.read_text(encoding="utf-8")) if xref_path.is_file() else {}
    errors = set()
    targets = set()
    lookups = set()

    if max_total_bytes is not None and total_bytes > max_total_bytes:
        top = ", ".join(
            f"{rel} ({size / (1024 * 1024):.1f} MiB)"
            for size, rel in sorted(file_sizes, reverse=True)[:3]
        )
        errors.add(
            f"site total size {total_bytes / (1024 * 1024):.1f} MiB exceeds "
            f"limit {max_total_bytes / (1024 * 1024):.1f} MiB (largest: {top})"
        )
    if max_html_bytes is not None:
        for size, rel in sorted(html_sizes, reverse=True):
            if size > max_html_bytes:
                errors.add(
                    f"{rel}: HTML size {size / (1024 * 1024):.2f} MiB exceeds "
                    f"limit {max_html_bytes / (1024 * 1024):.2f} MiB"
                )

    def target(url, source):
        parsed = urlparse(url)
        if parsed.scheme not in ("http", "https") or parsed.netloc != "blueprint.invalid":
            return
        path = unquote(parsed.path)
        if not path.startswith(base_path):
            errors.add(f"{source}: target escapes project base {base_path}: {url}")
            return
        relative = path[len(base_path):]
        if not relative or relative.endswith("/"):
            relative += "index.html"
        file = (site / relative).resolve()
        if not file.is_relative_to(site) or not file.is_file():
            errors.add(f"{source}: missing local target: {url}")
            return
        targets.add(url)
        fragment = unquote(parsed.fragment)
        if fragment and relative in pages and fragment not in pages[relative].ids:
            errors.add(f"{source}: missing fragment: {url}")
        if relative == "find/index.html":
            query = parse_qs(parsed.query)
            if "domain" in query and "name" in query:
                domain, name = query["domain"][0], query["name"][0]
                if (domain, name) in lookups:
                    return
                lookups.add((domain, name))
                entries = xrefs.get(domain, {}).get("contents", {}).get(name, [])
                if not entries:
                    errors.add(f"{source}: missing native lookup: {domain}/{name}")
                for entry in entries:
                    # Native xref addresses are relative to the site root,
                    # including when the site is hosted under a project prefix.
                    destination = urljoin(site_url, entry["address"].lstrip("/"))
                    target(destination + "#" + entry["id"], source)

    for relative, page in pages.items():
        page_url = urljoin(site_url, relative)
        base = urljoin(page_url, page.base) if page.base is not None else page_url
        for link in page.links:
            target(urljoin(base, link), relative)
    return sorted(errors), {
        "htmlFiles": len(pages),
        "fileCount": len(all_files),
        "totalBytes": total_bytes,
        "maxFileBytes": max_file_bytes,
        "maxFile": max_file,
        "maxHtmlBytes": max_html_size,
        "maxHtml": max_html,
        "localTargets": len(targets),
        "nativeLookups": len(lookups),
        "basePath": base_path,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("--base-path", default="/")
    parser.add_argument(
        "--max-total-mb",
        type=float,
        default=None,
        help="Optional upper bound on total uncompressed site size in MiB.",
    )
    parser.add_argument(
        "--max-html-mb",
        type=float,
        default=None,
        help="Optional upper bound on any single HTML file size in MiB.",
    )
    args = parser.parse_args()
    max_total_bytes = None if args.max_total_mb is None else int(args.max_total_mb * 1024 * 1024)
    max_html_bytes = None if args.max_html_mb is None else int(args.max_html_mb * 1024 * 1024)
    errors, counts = check(
        args.site,
        args.base_path,
        max_total_bytes=max_total_bytes,
        max_html_bytes=max_html_bytes,
    )
    for error in errors:
        print(error)
    print(json.dumps({"ok": not errors, **counts, "errors": len(errors)}, sort_keys=True))
    return bool(errors)


if __name__ == "__main__":
    raise SystemExit(main())
