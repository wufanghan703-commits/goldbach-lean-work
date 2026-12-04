"""Watch the desk for re-opened cut tasks, claim a splittable one and fire it.

Read-only until a task with ``takes_cuts`` appears; then it fetches the
statement, checks whether ``tools/fire_cut.py`` supports the shape, claims that
single task, and runs ``fire_cut.py --submit`` once. No retries: any failure is
logged and the watcher moves on.

Usage:  py -X utf8 tools/cutwatch.py [--interval 3] [--pages 2] [--once] [--no-submit]
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

SITE = "https://www.goldbach.tech"
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT.parent / ".tmp" / "cutwatch"
CUTPOOL = ROOT.parent / ".tmp" / "cutfiles3"
LEASE = ROOT / ".git" / "goldbach-lease.json"


def log(message: str) -> None:
    line = time.strftime("%H:%M:%S ") + message
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "watch.log").open("a", encoding="utf-8") as handle:
        handle.write(line + "\n")
    print(line, flush=True)


def fetch_page(offset: int, limit: int = 100) -> dict:
    url = f"{SITE}/api/tasks?limit={limit}&offset={offset}"
    req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "dsh-cutwatch"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def open_cuts(pages: int):
    found, available = [], None
    for page in range(pages):
        payload = fetch_page(page * 100)
        available = payload.get("available", available)
        for task in payload.get("tasks", []):
            ident = str(task.get("id", ""))
            if ident.startswith("L-goldbach-cut-") and not task.get("proved") and task.get("takes_cuts"):
                found.append(task)
        if len(payload.get("tasks", [])) < 100:
            break
    return available, found


def fetch_task(ident: str):
    url = f"{SITE}/api/task?lemma={ident}"
    req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "dsh-cutwatch"})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            return json.load(resp)
    except Exception as exc:
        log(f"task-fetch {ident} {type(exc).__name__}: {exc}")
        return None


def supported_kind(statement: str):
    sys.path.insert(0, str(ROOT / "tools"))
    import cutsplit  # noqa: PLC0415

    parsed = cutsplit.parse(statement or "")
    if parsed is None:
        return None
    kind = cutsplit.classify(parsed)
    return None if kind == "unsupported" else kind


def clean_env() -> dict:
    env = dict(os.environ)
    for key in list(env):
        if key.startswith("GIT_CONFIG"):
            env.pop(key, None)
    env.setdefault("PYTHONIOENCODING", "utf-8")
    return env


def git(*args) -> int:
    proc = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=clean_env())
    return proc.returncode


def git_is_clean() -> bool:
    proc = subprocess.run(["git", "status", "--porcelain", "--untracked-files=all"],
                          cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=clean_env())
    return proc.returncode == 0 and not proc.stdout.strip()


def acquire_lock() -> bool:
    lock = OUT / "watcher.lock"
    OUT.mkdir(parents=True, exist_ok=True)
    try:
        pid = int(lock.read_text(encoding="utf-8").strip())
        if pid != os.getpid():
            try:
                os.kill(pid, 0)
                return False
            except OSError:
                pass
    except (OSError, ValueError):
        pass
    lock.write_text(str(os.getpid()), encoding="utf-8")
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--interval", type=float, default=3.0)
    ap.add_argument("--pages", type=int, default=2)
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--no-submit", action="store_true")
    args = ap.parse_args()

    if not args.once and not acquire_lock():
        log("another watcher is alive - exit")
        return 0
    OUT.mkdir(parents=True, exist_ok=True)
    seen = set()
    try:
        seen = set(json.loads((OUT / "seen.json").read_text(encoding="utf-8")))
    except (OSError, ValueError):
        pass

    polls = 0
    while True:
        try:
            available, found = open_cuts(args.pages)
        except Exception as exc:
            log(f"poll-error {type(exc).__name__}: {exc}")
            if args.once:
                return 1
            time.sleep(args.interval)
            continue

        fresh = [t for t in found if t.get("id") not in seen]
        for task in fresh:
            ident = task["id"]
            seen.add(ident)
            if LEASE.exists():
                log(f"{ident} lease-present skip")
                continue
            detail = fetch_task(ident)
            if not detail:
                continue
            kind = supported_kind(detail.get("statement", ""))
            if not kind:
                log(f"{ident} unsupported-shape skip")
                continue
            log(f"{ident} kind={kind} claiming")
            if not git_is_clean():
                log("worktree dirty - refuse claim")
                continue
            cands = ident
            try:
                ranked = json.loads((CUTPOOL / "pool_ranked.json").read_text(encoding="utf-8"))
                ids = [r["id"] for r in ranked][:50]
                if ident not in ids:
                    ids.insert(0, ident)
                cands = ",".join(ids)
            except (OSError, ValueError):
                pass
            proc = subprocess.run([sys.executable, "-X", "utf8", "tools/goldbach.py", "claim",
                                   "--problem", "goldbach", "--kind", "cut", "--candidates", cands],
                                  cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                                  env=clean_env(), timeout=600)
            log(f"claim exit={proc.returncode} {(proc.stdout + proc.stderr).strip()[-300:]}")
            if not LEASE.exists():
                continue
            try:
                (OUT / "lease.json").write_text(LEASE.read_text(encoding="utf-8"), encoding="utf-8")
            except OSError as exc:
                log(f"lease-copy-error {exc}")
            cmd = [sys.executable, "-X", "utf8", "tools/fire_cut.py", "--skip-compile"]
            if not args.no_submit:
                cmd.append("--submit")
            fire = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                                  errors="replace", env=clean_env(), timeout=3600)
            log(f"fire exit={fire.returncode} {(fire.stdout + fire.stderr).strip()[-500:]}")
            git("checkout", "--", "lean")
            git("clean", "-fdq", "lean/Conjectures/Cuts")
            if fire.returncode != 0 and LEASE.exists():
                rel = subprocess.run([sys.executable, "-X", "utf8", "tools/goldbach.py", "release", "not_a_fit"],
                                     cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                                     errors="replace", env=clean_env(), timeout=300)
                log(f"release-after-failure exit={rel.returncode} {(rel.stdout + rel.stderr).strip()[-200:]}")
            if fire.returncode == 0:
                reset = git("reset", "--hard", "HEAD~1")
                log(f"reset-after-submit exit={reset}")
                for stale in (LEASE, LEASE.with_name("goldbach-claim-pending.json")):
                    try:
                        stale.unlink(missing_ok=True)
                    except OSError as exc:
                        log(f"lease-unlink-error {exc}")
                log(f"{ident} submitted; keep watching")
            (OUT / "seen.json").write_text(json.dumps(sorted(seen)), encoding="utf-8")
            if args.once:
                return 0

        (OUT / "seen.json").write_text(json.dumps(sorted(seen)), encoding="utf-8")
        if args.once:
            log(f"once: available={available} found={len(found)} fresh={len(fresh)}")
            return 0
        polls += 1
        if polls % 10 == 0:
            log(f"tick polls={polls} available={available} found={len(found)} fresh={len(fresh)}")
        time.sleep(args.interval)


if __name__ == "__main__":
    raise SystemExit(main())
