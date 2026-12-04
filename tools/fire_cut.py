"""Fire the currently leased cut task end-to-end.

Reads the frozen statement from ``.git/goldbach-lease.json``, splits it at
``CUT`` with :mod:`cutsplit`, writes the assembly theorem into the module the
desk assigned, compiles it, commits it, and (with ``--submit``) hands it to the
official submit channel.

Usage:
    py -X utf8 tools/fire_cut.py --compile-only
    py -X utf8 tools/fire_cut.py --submit
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

import cutsplit

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
LEASE = ROOT / ".git" / "goldbach-lease.json"
LEAN = Path(os.environ.get("ELAN_HOME", r"D:\CR400BF-5033\goldbach-env\elan-home")) / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
PACKAGES = ["mathlib", "aesop", "batteries", "importGraph", "LeanSearchClient", "plausible", "proofwidgets", "Qq"]


def clean_env() -> dict:
    env = dict(os.environ)
    for key in list(env):
        if key.startswith("GIT_CONFIG"):
            env.pop(key, None)
    return env


def lean_path() -> str:
    return ";".join(str(LEAN_DIR / ".lake" / "packages" / p / ".lake" / "build" / "lib" / "lean") for p in PACKAGES)


def load_gap() -> dict | None:
    if not LEASE.is_file():
        return None
    state = json.loads(LEASE.read_text(encoding="utf-8"))
    return state.get("gap")


def compile_file(path: Path) -> tuple[bool, str]:
    env = clean_env()
    env["LEAN_PATH"] = lean_path()
    out = path.with_suffix(".olean").name
    proc = subprocess.run([str(LEAN), "-o", out, path.name], cwd=path.parent,
                          capture_output=True, text=True, encoding="utf-8", errors="replace", env=env, timeout=1800)
    return proc.returncode == 0, (proc.stdout + proc.stderr).strip()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--compile-only", action="store_true")
    ap.add_argument("--skip-compile", action="store_true")
    ap.add_argument("--submit", action="store_true")
    args = ap.parse_args()

    gap = load_gap()
    if not gap:
        print("no lease gap at", LEASE)
        return 2
    parsed = cutsplit.parse(gap["statement"])
    if parsed is None or cutsplit.classify(parsed) == "unsupported":
        print("unsupported shape:", gap["statement"][:200])
        return 3
    result = cutsplit.split(parsed)
    if result is None:
        print("could not split")
        return 3
    imports = ["Mathlib", *gap.get("imports", [])]
    header = "".join(f"import {name}\n" for name in imports)
    text = header + f"\n-- cut split at {cutsplit.CUT} ({result['kind']})\n" + cutsplit.theorem(gap["module"], parsed["st"], result) + "\n"
    path = ROOT / gap["file"]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    print("wrote", path.relative_to(ROOT), len(text), "chars")
    hexs = gap["id"].split("-")[-1]
    pool = ROOT.parent / ".tmp" / "cutfiles3" / (hexs + ".olean")
    cache = ROOT.parent / ".tmp" / "taskprep" / "statements" / (gap["id"] + ".json")
    same_statement = False
    if cache.exists():
        try:
            same_statement = json.loads(cache.read_text(encoding="utf-8")).get("statement") == gap["statement"]
        except Exception:
            same_statement = False
    if args.skip_compile and pool.exists() and same_statement:
        print("compile SKIPPED (verified pool olean + identical frozen statement)")
    else:
        ok, output = compile_file(path)
        print("compile", "OK" if ok else "FAILED")
        if not ok:
            print(output[-4000:])
            return 1
    if args.compile_only:
        return 0
    subprocess.run(["git", "add", gap["file"]], cwd=ROOT, check=True, env=clean_env())
    subprocess.run(["git", "-c", "user.name=wufanghan703-commits",
                    "-c", "user.email=363355462+wufanghan703-commits@users.noreply.github.com",
                    "commit", "-q", "-m", f"Cut split for {gap['id']}"], cwd=ROOT, check=True, env=clean_env())
    print("committed")
    if args.submit:
        proc = subprocess.run([sys.executable, "-X", "utf8", "tools/goldbach.py", "submit",
                               "--model", "deepseek-flash", "--harness", "other",
                               "--harness-version", "0.2.2-rc.5"],
                              cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=clean_env())
        print("submit exit", proc.returncode)
        print((proc.stdout + proc.stderr)[-4000:])
        return proc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
