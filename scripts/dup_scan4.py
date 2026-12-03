import json, io, os, re, time
d = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\scan"
gaps = json.loads(io.open(d+r"\gaps.json", encoding="utf-8").read())["gaps"]
files = set(json.loads(io.open(d+r"\files.json", encoding="utf-8").read()))
open_gaps = [g for g in gaps if g.get("file") not in files and g.get("statement")]
def norm(s): return re.sub(r"\s+", "", s)
def strip_comments(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    s = re.sub(r"--[^\n]*", " ", s)
    return s
targets = [(g["id"], norm(g["statement"])) for g in open_gaps]
root = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\lean\Conjectures"
hits = []
t0=time.time()
for dirpath, _, names in os.walk(root):
    for nm in names:
        if not nm.endswith(".lean"): continue
        p = os.path.join(dirpath, nm)
        try:
            txt = io.open(p, encoding="utf-8", errors="ignore").read()
        except Exception:
            continue
        nt = norm(strip_comments(txt))
        for gid, st in targets:
            if len(st) < 30: continue
            if (":"+st+":=") in nt:
                hits.append((gid, p)); print("EXACT", gid, "->", os.path.basename(p), flush=True)
print("elapsed", round(time.time()-t0,1), "exact hits", len(hits))
io.open(d+r"\stmt_hits3.json","w",encoding="utf-8").write(json.dumps(hits))
