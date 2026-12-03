"""Pre-build desk cut splits for high-score cut tasks (pre-work before window).

The tasks' own `imports` list names platform modules that are not available
locally, so splits are generated with `import Mathlib` only.  Generation is
instant; compiling one split costs ~40-60 s locally once the cache is warm.

Usage:
  py -X utf8 prep.py --top 120 --generate-only
  py -X utf8 prep.py --top 120 --compile-top 6
  py -X utf8 prep.py --ids a,b,c
"""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import time
import urllib.parse
import urllib.request

sys.path.insert(0, r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\tools")
import cutsplit  # noqa: E402

WS = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace")
OUT = WS / ".tmp" / "cutfiles3"
LOG = OUT / "prep.log"
LEAN = pathlib.Path(r"D:\CR400BF-5033\goldbach-env\elan-home\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe")
ROOT = WS / "goldbach-proofs" / "lean"
PACKAGES = ["mathlib", "aesop", "batteries", "importGraph", "LeanSearchClient", "plausible", "proofwidgets", "Qq"]
CACHE = WS / ".tmp" / "taskprep" / "statements"


def log(msg: str) -> None:
    line = f"{time.strftime('%H:%M:%S')} {msg}"
    print(line, flush=True)
    with LOG.open("a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def fetch(ident: str):
    CACHE.mkdir(parents=True, exist_ok=True)
    cached = CACHE / (ident + ".json")
    if cached.exists():
        return json.loads(cached.read_text(encoding="utf-8"))
    url = "https://www.goldbach.tech/api/task?lemma=" + urllib.parse.quote(ident)
    with urllib.request.urlopen(url, timeout=40) as resp:
        data = json.load(resp)
    cached.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    return data


def lean_path() -> str:
    return ";".join(str(ROOT / ".lake" / "packages" / p / ".lake" / "build" / "lib" / "lean") for p in PACKAGES)


def render(ident: str):
    """Return (kind, text, path) for a splittable task, or (kind, None, None)."""
    d = fetch(ident)
    st = d.get("statement") or ""
    module = d.get("module") or ""
    parsed = cutsplit.parse(st) if st else None
    kind = cutsplit.classify(parsed) if parsed is not None else "unsupported"
    if kind == "unsupported":
        return kind, None, None
    if not module:
        module = "Conjectures.Cuts.Cut" + ident.split("L-goldbach-cut-")[-1]
    result = cutsplit.split(parsed)
    body = cutsplit.theorem(module, parsed["st"], result)
    body = body.replace("  dsimp only at h₁ h₂\n", "  try dsimp only at h₁ h₂\n")
    text = "import Mathlib\n" + f"\n-- prebuilt split at {cutsplit.CUT} ({result['kind']})\n" + body + "\n"
    path = OUT / (ident.split("L-goldbach-cut-")[-1] + ".lean")
    path.write_text(text, encoding="utf-8")
    return kind, text, path


def build(ident: str, compile_it: bool) -> dict:
    try:
        kind, text, path = render(ident)
    except Exception as exc:
        return {"id": ident, "status": "fetch-error", "err": str(exc)}
    if text is None:
        return {"id": ident, "status": "unsupported", "kind": kind}
    rec = {"id": ident, "status": "generated", "kind": kind, "chars": len(text), "file": str(path)}
    if not compile_it:
        return rec
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path()
    t0 = time.time()
    proc = subprocess.run([str(LEAN), "-o", str(path.with_suffix(".olean")), str(path)],
                          capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    dt = round(time.time() - t0, 1)
    if proc.returncode == 0:
        rec.update(status="ok", seconds=dt)
    else:
        tail = [ln for ln in (proc.stdout + proc.stderr).splitlines() if ln.strip()][-3:]
        rec.update(status="compile-error", seconds=dt, err=" | ".join(tail)[:400])
    return rec


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=0)
    ap.add_argument("--ids", default="")
    ap.add_argument("--generate-only", action="store_true")
    ap.add_argument("--compile-top", type=int, default=0)
    ap.add_argument("--sleep", type=float, default=4.0)
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    rows = json.loads((WS / ".tmp" / "taskprep" / "tasks.json").read_text(encoding="utf-8"))
    if args.ids:
        ids = [x.strip() for x in args.ids.split(",") if x.strip()]
    else:
        cuts = sorted([r for r in rows if r["cut"] and not r["takes_cuts"]], key=lambda x: -(x["points"] or 0))
        ids = [r["id"] for r in cuts[: args.top]]
    summary = []
    compiled = 0
    for ident in ids:
        want_compile = (not args.generate_only) and compiled < args.compile_top
        res = build(ident, want_compile)
        if res.get("status") == "ok":
            compiled += 1
        summary.append(res)
        log(f"{ident} {res.get('status')} kind={res.get('kind')} chars={res.get('chars')} {res.get('seconds', '')}s {res.get('err', '')}")
        (OUT / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")
        with (OUT / "all.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(res, ensure_ascii=False) + "\n")
        time.sleep(args.sleep)
    ok = sum(1 for r in summary if r["status"] in ("ok", "generated"))
    err = sum(1 for r in summary if r["status"] == "compile-error")
    log(f"DONE generated={ok}/{len(summary)} compile-errors={err} compiled-ok={compiled}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
