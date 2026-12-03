"""make_manifest.py - 汇总 .tmp/cutfiles2 下所有拆题文件为 manifest.json（不依赖 plan 是否仍含该题）。"""
import json
import pathlib
import re

WORK = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\cutfiles2")
plan = {}
pfile = WORK / "plan.json"
if pfile.exists():
    for item in json.loads(pfile.read_text(encoding="utf-8")):
        plan[item["gap"]] = item

rows = []
for lean in sorted(WORK.glob("Cut*.lean")):
    hexid = lean.stem[3:]
    olean = lean.with_suffix(".olean")
    text = lean.read_text(encoding="utf-8")
    kind = "T2" if text.splitlines()[2].startswith("-- T2") else "T1"
    gap = f"L-goldbach-cut-{hexid}"
    meta = plan.get(gap, {})
    rows.append({
        "gap": gap,
        "hex": hexid,
        "module": f"Conjectures.Cuts.Cut{hexid}",
        "points": meta.get("points"),
        "shape": kind,
        "file": lean.name,
        "chars": lean.stat().st_size,
        "compiled": olean.exists(),
    })
rows.sort(key=lambda r: -(r["points"] or 0))
out = {
    "generated_at": "2026-12-03",
    "cut_channel": "frozen (cuts_closed)",
    "note": "解冻后：claim gap → 拷 lean 到 lean/Conjectures/Cuts/ → 本地编译 → goldbach.py submit",
    "verified": sum(r["compiled"] for r in rows),
    "total": len(rows),
    "splits": rows,
}
(WORK / "manifest.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
print("rows", len(rows), "compiled", out["verified"])
for r in rows:
    print(r["points"], r["gap"], r["shape"], "compiled" if r["compiled"] else "NOT-COMPILED")
