import importlib.util, io, json, pathlib, sys
repo = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs")
spec = importlib.util.spec_from_file_location("gb", repo / "tools" / "goldbach.py")
gb = importlib.util.module_from_spec(spec); spec.loader.exec_module(gb)
tmp = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp")
data = io.open(tmp / "draft_grimmelt.lean", "rb").read()
gap = {"module": "Conjectures.Cuts.Cuta8e7fc74eb50554949a90a62", "imports": []}
try:
    gb.local_check_proof(data, gap, repo)
    print("GUARD: PASS")
except SystemExit as e:
    print("GUARD: FAIL", e)