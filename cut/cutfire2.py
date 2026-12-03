"""cutfire2.py - 拆题发射流水线（解冻即用）。

用法
  --plan N          扫描前 N 个 cut 题，筛出形状受支持的候选，按分数排序写 .tmp/cutfiles2/plan.json
  --check <gap>     空真检测 + 形状判定（不写文件）
  --gen <gap>       生成 split 文件到 .tmp/cutfiles2/Cut<hex>.lean
  --compile <file>  用本地 Mathlib 编译验证
  --fire  <gap>     （解冻后）claim → 写 repo 文件 → 编译 → submit；默认只打印计划

形状
  T1: `∃ (xK : ℕ), ∀ (xM : ℕ), xK ≤ xM → <rest>`
  T2: `∀ (x1 : τ) ... , <hyps> → ∃ (xK : ℕ), ∀ (xM : ℕ), xK ≤ xM → <rest>`
  其他形状判 unsupported。

分拆
  child1 = 原语句，在 `xK ≤ xM → ` 后插入 `xM ≤ CUT → `
  child2 = 去掉外层 ∃，直接 `∀ (xM : ℕ)（及 T2 的 ∀ 前缀）, CUT ≤ xM → <rest>`
  装配：witness = max K₁ CUT；`le_total xM CUT` 两支；无需知道 rest 的假设形态。
"""
import argparse
import json
import os
import re
import subprocess
import sys
import urllib.parse
import urllib.request

SITE = "https://www.goldbach.tech"
WORKSPACE = r"D:\CR400BF-5033\工具\dsh-data\default-workspace"
REPO = os.path.join(WORKSPACE, "goldbach-proofs")
OUT = os.path.join(WORKSPACE, ".tmp", "cutfiles2")
LEAN = r"D:\CR400BF-5033\goldbach-env\elan-home\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
PACKAGES = ["mathlib", "aesop", "batteries", "importGraph", "LeanSearchClient",
            "plausible", "proofwidgets", "Qq"]
CUT = 1000000

T1 = re.compile(r"^∃ \((x\d+) : ℕ\), ∀ \((x\d+) : ℕ\), \1 ≤ \2 → ", re.S)
T2 = re.compile(r"^(∀ .*?→ )∃ \((x\d+) : ℕ\), ∀ \((x\d+) : ℕ\), \2 ≤ \3 → ", re.S)


def fetch(gap_id):
    url = f"{SITE}/api/task?lemma={urllib.parse.quote(gap_id)}"
    with urllib.request.urlopen(url, timeout=60) as stream:
        return json.load(stream)


def lean_path():
    base = os.path.join(REPO, "lean", ".lake", "packages")
    return ";".join(os.path.join(base, p, ".lake", "build", "lib", "lean") for p in PACKAGES)


def compile_file(path):
    path = os.path.abspath(path)
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path()
    out = os.path.splitext(path)[0] + ".olean"
    proc = subprocess.run([LEAN, "-o", out, path], capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=env,
                          cwd=os.path.dirname(path))
    text = (proc.stdout or "") + (proc.stderr or "")
    errors = [ln for ln in text.splitlines() if "error" in ln.lower()]
    for line in errors[:12]:
        print("  ", line)
    return proc.returncode == 0, errors


def top_binders(prefix):
    head, _, cond = prefix.partition(", ")
    nparams = len(re.findall(r"\((x\d+) :", head))
    cond = cond.strip()
    if cond.endswith("→"):
        cond = cond[:-1]
    nthyps = cond.count("→") + (1 if cond.strip() else 0)
    return nparams, nthyps


def contradictions(rest):
    hits = []
    bounds = {}
    for part in re.findall(r"[^→;]+", rest):
        m = re.search(r"(x\d+)\s*≤\s*(\d+)", part)
        if m:
            v, c = m.group(1), int(m.group(2))
            lo = bounds.setdefault(v, [None, None])
            lo[0] = max(lo[0] or 0, c)
        m = re.search(r"[\(（]?(\d+)\s*[\)）]?\s*<\s*(x\d+)", part)
        if m:
            v, c = m.group(2), int(m.group(1))
            lo = bounds.setdefault(v, [None, None])
            lo[1] = min(lo[1] if lo[1] is not None else 10**18, c)
    for v, (lo, hi) in bounds.items():
        if lo is not None and hi is not None and hi <= lo:
            hits.append(f"{v}: 下界 {lo} ≥ 上界 {hi}（区间为空）")
    return hits


def classify(st):
    if T1.match(st):
        return "T1"
    if T2.match(st):
        return "T2"
    return "unsupported"


def build(d):
    st = d["statement"]
    hexid = d["id"].split("-cut-")[1]
    kind = classify(st)
    if kind == "unsupported":
        return None
    if kind == "T1":
        m = T1.match(st)
        kvar, mvar = m.group(1), m.group(2)
        body_rest = st[m.end():]
        child1 = st[:m.end()] + f"{mvar} ≤ {CUT} → " + body_rest
        child2 = f"∀ ({mvar} : ℕ), {CUT} ≤ {mvar} → " + body_rest
    else:
        m = T2.match(st)
        prefix, kvar, mvar = m.group(1), m.group(2), m.group(3)
        body_rest = st[m.end():]
        child1 = st[:m.end()] + f"{mvar} ≤ {CUT} → " + body_rest
        child2 = prefix + f"∀ ({mvar} : ℕ), {CUT} ≤ {mvar} → " + body_rest

    notes = contradictions(body_rest)
    for part in re.findall(r"[^→;]+", body_rest):
        mm = re.search(re.escape(mvar) + r"\s*≤\s*(\d+)", part)
        if mm and int(mm.group(1)) < CUT:
            notes.append(f"child2 空真：{mvar} 有上界 {mm.group(1)} < CUT")

    head = ["import Mathlib", "",
            f"-- {kind} split at {CUT}",
            f"-- child 1: {kvar} ≤ {mvar} 且 {mvar} ≤ {CUT}",
            f"-- child 2: {CUT} ≤ {mvar}", "",
            f"theorem Conjectures.Cuts.Cut{hexid}",
            f"    (h₁ : ({child1}))",
            f"    (h₂ : ({child2})) :",
            f"    ({st}) := by"]
    if kind == "T1":
        lines = [
            "  rcases h₁ with ⟨K₁, hK₁⟩",
            f"  refine ⟨max K₁ {CUT}, ?_⟩",
            f"  intro {mvar} h{mvar}",
            f"  rcases le_total {mvar} {CUT} with h | h",
            f"  · exact hK₁ {mvar} (le_trans (le_max_left _ _) h{mvar}) h",
            f"  · exact h₂ {mvar} h",
        ]
    else:
        nparams, nthyps = top_binders(prefix)
        fresh = [f"a{i+1}" for i in range(nparams)]
        hyps = [f"hc{i+1}" for i in range(nthyps)]
        args = " ".join(fresh + hyps)
        lines = [
            f"  refine fun {args} => ?_",
            f"  rcases (h₁ {args}) with ⟨K₁, hK₁⟩",
            f"  refine ⟨max K₁ {CUT}, ?_⟩",
            f"  intro {mvar} h{mvar}",
            f"  rcases le_total {mvar} {CUT} with h | h",
            f"  · exact hK₁ {mvar} (le_trans (le_max_left _ _) h{mvar}) h",
            f"  · exact h₂ {args} {mvar} h",
        ]
    text = "\n".join(head + lines) + "\n"
    return {"kind": kind, "hexid": hexid, "text": text, "notes": notes,
            "child1": child1, "child2": child2}


def cmd_plan(limit, top):
    opener = urllib.request.build_opener()
    tasks, off = [], 0
    while len(tasks) < limit:
        d = json.load(opener.open(f"{SITE}/api/tasks?limit=100&offset={off}", timeout=60))
        tasks += d["tasks"]
        off += 100
        if not d["tasks"] or len(tasks) >= d["available"]:
            break
    cuts = [t for t in tasks if "-cut-" in t["id"]]
    rows = []
    for t in cuts:
        try:
            d = fetch(t["id"])
        except Exception:
            continue
        st = d.get("statement") or ""
        kind = classify(st)
        if kind == "unsupported":
            continue
        rows.append({"gap": t["id"], "points": t["points"], "kind": kind,
                     "claims_closed": d.get("claims_closed"),
                     "takes_cuts": d.get("takes_cuts")})
    rows.sort(key=lambda r: -r["points"])
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "plan.json"), "w", encoding="utf-8") as fh:
        json.dump(rows, fh, ensure_ascii=False, indent=1)
    print(f"scanned {len(cuts)} cut tasks, supported {len(rows)}")
    for r in rows[:top]:
        print(r["points"], r["gap"], r["kind"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--plan", type=int)
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--gen")
    ap.add_argument("--check")
    ap.add_argument("--compile", dest="compile_path")
    ap.add_argument("--fire")
    args = ap.parse_args()
    if args.plan:
        cmd_plan(args.plan, args.top)
        return 0
    gap = args.gen or args.check or args.fire
    if gap:
        d = fetch(gap)
        built = build(d)
        if built is None:
            print("unsupported shape:", d.get("statement", "")[:120])
            return 1
        print(f"{d['id']} points={d['points']} kind={built['kind']} hex={built['hexid']}")
        print("VACUOUS-CHECK:", " | ".join(built["notes"]) if built["notes"] else "clear")
        if args.check:
            return 0
        os.makedirs(OUT, exist_ok=True)
        path = os.path.join(OUT, f"Cut{built['hexid']}.lean")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(built["text"])
        print("wrote", path, len(built["text"]), "chars")
        if args.fire:
            print("FIRE PLAN: claim", gap, "->", os.path.join(REPO, d["file"]))
            return 0
        return 0
    if args.compile_path:
        ok, errors = compile_file(args.compile_path)
        print("compile", "OK" if ok else "FAIL")
        return 0 if ok else 1
    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
