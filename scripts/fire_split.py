"""Fire a parked split draft against the live cut lease.

Usage:
  python fire_split.py --repo <goldbach-proofs> [--dry-run]
  python fire_split.py --repo <goldbach-proofs> --apply

Reads <repo>/.git/goldbach-lease.json (created by `goldbach.py claim --kind cut`),
regenerates the assigned .lean file from the matching parked draft
(.tmp/ready_splits/Cut*.lean), runs the static guard, and with --apply
compiles, commits the single file, and submits.

Split drafts live in .tmp/ready_splits/; the gap -> draft mapping is DRAFTS below.
"""
import argparse
import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

TMP = Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp")
DRAFTS = {
    "L-goldbach-dyadic-exception-little-o-sqrt": "Cut05538635585ccba812113101.lean",
    "L-goldbach-dyn-ultrashort-restricted-hit": "Cutb63e813c1903ce6849a26db6.lean",
    "L-goldbach-linnik-five-unconditional": "Cut45272f3891783e5f79426682.lean",
    "L-goldbach-fixed-shift-sextic-goldbach": "Cut5a2e132400fe3b12e771d3a1.lean",
}
PY = r"D:\CR400BF-5033\工具\dsh-data\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe"
LAKE = r"D:\CR400BF-5033\goldbach-env\elan-home\toolchains\leanprover--lean4---v4.36.0\bin\lake.exe"
ELAN = r"D:\CR400BF-5033\goldbach-env\elan-home"


def cleanup(repo: Path, reason: str):
    """Return a stuck lease to the desk and restore a clean main checkout."""
    env = dict(os.environ)
    env["ELAN_HOME"] = ELAN
    env["PATH"] = ELAN + r"\bin;C:\Program Files\Git\cmd;" + env.get("PATH", "")
    r = subprocess.run([PY, "-X", "utf8", "tools/goldbach.py", "release", reason],
                       cwd=str(repo), env=env, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    print("RELEASE", reason, "exit", r.returncode, (r.stdout or "").strip()[-120:])
    subprocess.run(["git", "switch", "main"], cwd=str(repo), capture_output=True,
                   text=True, encoding="utf-8", errors="replace")
    lease = repo / ".git" / "goldbach-lease.json"
    if lease.exists():
        lease.unlink()
    print("CLEANED checkout back on main")


def load_goldbach(repo: Path):
    spec = importlib.util.spec_from_file_location("gb", repo / "tools" / "goldbach.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build(repo: Path):
    lease = json.loads((repo / ".git" / "goldbach-lease.json").read_text(encoding="utf-8"))
    gap = lease["gap"]
    gid, module, stmt = gap["id"], gap["module"], gap["statement"]
    target = repo / gap["file"]
    draft_name = DRAFTS.get(gid)
    if draft_name is None:
        print(f"NO_DRAFT for gap {gid}")
        return None
    draft = (TMP / "ready_splits" / draft_name).read_text(encoding="utf-8")
    idx = draft.index("theorem ")
    head, tail = draft[:idx], draft[idx:]
    old_name = tail[len("theorem "):tail.index(" :")]
    # keep the draft's premise binders (h₁ : …) (h₂ : …); only rename the theorem
    text = head + "theorem " + module + tail[len("theorem ") + len(old_name):]
    norm = " ".join(stmt.split())
    check = "OK" if norm in " ".join(text.split()) else "WARN statement not found verbatim"
    print(f"statement check: {check}")
    return gid, module, target, text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--apply", action="store_true")
    args = ap.parse_args()
    repo = Path(args.repo)
    built = build(repo)
    if built is None:
        return 1
    gid, module, target, text = built
    if args.dry_run or not args.apply:
        print(f"gap={gid}\nmodule={module}\nfile={target}")
        print("---- first 3 lines ----")
        print("\n".join(text.splitlines()[:3]))
        print("---- last 3 lines ----")
        print("\n".join(text.splitlines()[-3:]))
        return 0
    target.write_text(text, encoding="utf-8", newline="\n")
    gb = load_goldbach(repo)
    gap = {"module": module, "imports": []}
    data = target.read_bytes()
    err = gb.local_check_proof(data, gap, gb.Path(str(repo)))
    print("GUARD:", "PASS" if err is None else err)
    if err is not None:
        cleanup(repo, "does_not_elaborate")
        return 2
    env = dict(**__import__("os").environ)
    env["ELAN_HOME"] = ELAN
    env["PATH"] = ELAN + r"\bin;C:\Program Files\Git\cmd;" + env.get("PATH", "")
    lean = repo / "lean"
    rel = target.relative_to(lean)
    r = subprocess.run([LAKE, "env", "lean", str(rel)], cwd=str(lean), env=env,
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    print("COMPILE exit", r.returncode)
    if r.returncode != 0:
        print((r.stdout or "")[-1500:])
        print((r.stderr or "")[-1500:])
        cleanup(repo, "does_not_elaborate")
        return 3
    subprocess.run(["git", "add", str(rel)], cwd=str(repo), check=True)
    subprocess.run(["git",
                    "-c", "user.name=wufanghan703-commits",
                    "-c", "user.email=wufanghan703-commits@users.noreply.github.com",
                    "commit", "-m", f"Cut {gid} by interval split"], cwd=str(repo), check=True)
    r = subprocess.run([PY, "-X", "utf8", "tools/goldbach.py", "submit",
                        "--model", "deepseek-flash", "--harness", "other",
                        "--harness-version", "0.2.2-rc.5"],
                       cwd=str(repo), env=env, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    print("SUBMIT exit", r.returncode)
    print((r.stdout or "")[-1200:])
    print((r.stderr or "")[-600:])
    if r.returncode != 0:
        cleanup(repo, "other")
        return 4
    return 0


if __name__ == "__main__":
    sys.exit(main())
