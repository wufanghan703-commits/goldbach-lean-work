# -*- coding: utf-8 -*-
"""Download every artifact listed in MANIFEST.json and verify its sha256.

Prefers the GitHub contents API (raw media type) because raw.githubusercontent.com
can serve stale bytes for a few minutes after a commit. Falls back to the plain
raw URL. Set GH_TOKEN to raise the anonymous rate limit.

Usage:
  python fetch.py [--dest DIR] [--manifest PATH] [--only PREFIX]
"""
import argparse, hashlib, json, os, sys, urllib.request

def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()

def download(item, token):
    api = item.get("api_url")
    if api:
        headers = {"Accept": "application/vnd.github.raw", "User-Agent": "goldbach-fetch"}
        if token:
            headers["Authorization"] = "token " + token
        req = urllib.request.Request(api, headers=headers)
        with urllib.request.urlopen(req, timeout=120) as r:
            return r.read()
    with urllib.request.urlopen(item["url"], timeout=120) as r:
        return r.read()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dest", default="work")
    ap.add_argument("--manifest", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "MANIFEST.json"))
    ap.add_argument("--only", default="")
    args = ap.parse_args()
    token = os.environ.get("GH_TOKEN", "").strip()
    man = json.load(open(args.manifest, encoding="utf-8"))
    ok = bad = 0
    for item in man["files"]:
        rel = item["path"]
        if args.only and not rel.startswith(args.only):
            continue
        dst = os.path.join(args.dest, rel.replace("/", os.sep))
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if os.path.exists(dst):
            with open(dst, "rb") as f:
                if sha256_bytes(f.read()) == item["sha256"]:
                    print("cached %s" % rel); ok += 1; continue
        print("fetch  %s" % rel)
        try:
            data = download(item, token)
        except Exception as e:
            print("  FAIL download: %s" % e); bad += 1; continue
        got = sha256_bytes(data)
        if got != item["sha256"]:
            print("  FAIL sha256 %s != %s" % (got[:12], item["sha256"][:12])); bad += 1; continue
        with open(dst, "wb") as f:
            f.write(data)
        print("  ok %d bytes" % len(data)); ok += 1
    print("DONE ok=%d bad=%d" % (ok, bad))
    return 0 if bad == 0 else 1

if __name__ == "__main__":
    sys.exit(main())
