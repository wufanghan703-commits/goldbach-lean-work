# -*- coding: utf-8 -*-
"""Publish a directory to GitHub as ONE atomic commit via the Git Data API.

Use when `git push` over github.com:443 is blocked but api.github.com works.
Requires GH_TOKEN (repo scope).

Usage:
  python publish_api.py [--dir .] [--repo owner/name] [--branch main] [--message "sync"]
"""
import argparse, base64, json, os, sys, time, urllib.request, urllib.error

API = "https://api.github.com"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default=".")
    ap.add_argument("--repo", default="wufanghan703-commits/goldbach-lean-work")
    ap.add_argument("--branch", default="main")
    ap.add_argument("--message", default="sync artifacts")
    args = ap.parse_args()
    token = os.environ.get("GH_TOKEN", "").strip()
    if not token:
        print("missing GH_TOKEN"); return 2
    hdrs = {"Authorization": "token " + token, "Accept": "application/vnd.github+json",
            "User-Agent": "goldbach-publish"}
    root = os.path.abspath(args.dir)

    def req(method, path, payload=None, retries=4):
        body = None if payload is None else json.dumps(payload).encode("utf-8")
        last = None
        for i in range(retries):
            try:
                r = urllib.request.Request(API + path, data=body, headers=hdrs, method=method)
                with urllib.request.urlopen(r, timeout=60) as resp:
                    data = resp.read()
                    return json.loads(data) if data else {}
            except urllib.error.HTTPError as e:
                last = "HTTP %d %s" % (e.code, e.read().decode("utf-8", "replace")[:200])
                if e.code in (401, 403, 404):
                    break
            except Exception as e:
                last = str(e)
            time.sleep(3 + 5 * i)
        raise RuntimeError("%s %s failed: %s" % (method, path, last))

    ref = req("GET", "/repos/%s/git/ref/heads/%s" % (args.repo, args.branch))
    parent = ref["object"]["sha"]
    commit = req("GET", "/repos/%s/git/commits/%s" % (args.repo, parent))
    base_tree = commit["tree"]["sha"]
    entries = []
    for r, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if d != ".git"]
        for n in names:
            full = os.path.join(r, n)
            rel = os.path.relpath(full, root).replace("\\", "/")
            data = open(full, "rb").read()
            blob = req("POST", "/repos/%s/git/blobs" % args.repo,
                       {"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"})
            entries.append({"path": rel, "mode": "100644", "type": "blob", "sha": blob["sha"]})
    tree = req("POST", "/repos/%s/git/trees" % args.repo, {"base_tree": base_tree, "tree": entries})
    newc = req("POST", "/repos/%s/git/commits" % args.repo,
               {"message": args.message, "tree": tree["sha"], "parents": [parent]})
    req("PATCH", "/repos/%s/git/refs/heads/%s" % (args.repo, args.branch),
        {"sha": newc["sha"], "force": False})
    print("published %d files -> %s" % (len(entries), newc["sha"]))
    return 0

if __name__ == "__main__":
    sys.exit(main())
