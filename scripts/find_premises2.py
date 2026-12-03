import json, io, os, re, time
d = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\scan"
t = io.open(d+r"\cut20dd.lean", encoding="utf-8").read()
def norm(s): return re.sub(r"\s+","",s)
def strip_comments(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    s = re.sub(r"--[^\n]*", " ", s)
    return s
def match_paren(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '(': depth += 1
        elif s[j] == ')':
            depth -= 1
            if depth == 0: return j + 1
    return -1
i = t.find("(err :"); j = match_paren(t, i)
k = t.find("(floor :", j); l = match_paren(t, k)
err_st = norm(t[i + len("(err :"):j - 1])
floor_st = norm(t[k + len("(floor :"):l - 1])
print("target lens:", len(err_st), len(floor_st))
root = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\lean\Conjectures"
t0 = time.time(); n = 0
for dirpath, _, names in os.walk(root):
    for nm in names:
        if not nm.endswith(".lean"): continue
        p = os.path.join(dirpath, nm)
        try: txt = io.open(p, encoding="utf-8", errors="ignore").read()
        except Exception: continue
        n += 1
        nt = norm(strip_comments(txt))
        if err_st in nt: print("err  in", os.path.relpath(p, root), flush=True)
        if floor_st in nt: print("floor in", os.path.relpath(p, root), flush=True)
print("scanned", n, "elapsed", round(time.time()-t0,1))
