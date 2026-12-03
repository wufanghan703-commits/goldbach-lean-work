import json, sys
from pathlib import Path
from hashlib import sha256

repo = Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs")
lease = json.loads((repo / ".git" / "goldbach-lease.json").read_text(encoding="utf-8"))
gap = lease["gap"]
stmt = gap["statement"]
MARK = "\u2200 (x6 : \u2115), x5 \u2264 x6 \u2192 "
idx = stmt.index(MARK)
head, body = stmt[:idx], stmt[idx + len(MARK):]
T = "1000000"
p1 = head + MARK + f"x6 \u2264 ({T} : \u2115) \u2192 " + body
p2 = head + MARK + f"({T} : \u2115) < x6 \u2192 " + body

proof = """
  dsimp only
  dsimp only at h\u2081 h\u2082
  rcases h\u2081 with \u27e8a\u2081, b\u2081, ha\u2081, hlt\u2081, hb\u2081, k\u2081, hk\u2081\u27e9
  rcases h\u2082 with \u27e8a\u2082, b\u2082, ha\u2082, hlt\u2082, hb\u2082, k\u2082, hk\u2082\u27e9
  refine \u27e8min a\u2081 a\u2082, max b\u2081 b\u2082, lt_min ha\u2081 ha\u2082, lt_of_le_of_lt (min_le_left a\u2081 a\u2082) hlt\u2081, lt_of_lt_of_le hb\u2081 (le_max_left b\u2081 b\u2082), max (max k\u2081 k\u2082) 1, ?_\u27e9
  intro x6 hx6
  have hx6' : (1 : \u211d) \u2264 (x6 : \u211d) := by
    have h1 : 1 \u2264 x6 := le_trans (le_max_right (max k\u2081 k\u2082) 1) hx6
    exact_mod_cast h1
  by_cases hle : x6 \u2264 """ + T + """
  \u00b7 have hk : k\u2081 \u2264 x6 := le_trans (le_trans (le_max_left k\u2081 k\u2082) (le_max_left (max k\u2081 k\u2082) 1)) hx6
    have h := hk\u2081 x6 hk hle
    refine le_trans h ?_
    exact mul_le_mul (le_max_left b\u2081 b\u2082) (Real.rpow_le_rpow_of_exponent_le hx6' (by linarith [min_le_left a\u2081 a\u2082])) (by positivity) (le_trans (le_of_lt hb\u2081) (le_max_left b\u2081 b\u2082))
  \u00b7 have hk : k\u2082 \u2264 x6 := le_trans (le_trans (le_max_right k\u2081 k\u2082) (le_max_left (max k\u2081 k\u2082) 1)) hx6
    have h := hk\u2082 x6 hk (not_le.mp hle)
    refine le_trans h ?_
    exact mul_le_mul (le_max_right b\u2081 b\u2082) (Real.rpow_le_rpow_of_exponent_le hx6' (by linarith [min_le_right a\u2081 a\u2082])) (by positivity) (le_trans (le_of_lt hb\u2082) (le_max_right b\u2081 b\u2082))
"""

text = (
    "import Mathlib\n"
    "-- child 1 en: the bound holds on the window x6 <= 1000000\n"
    "-- child 1 zh: 在 x6 <= 1000000 的窗口上该界成立\n"
    "-- child 2 en: the bound holds on the window 1000000 < x6\n"
    "-- child 2 zh: 在 1000000 < x6 的窗口上该界成立\n"
    "set_option maxHeartbeats 1000000 in\n"
    f"theorem {gap['module']} (h\u2081 : {p1}) (h\u2082 : {p2}) :\n"
    f"    ({stmt}) := by{proof}"
)
out = repo / gap["file"]
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(text, encoding="utf-8", newline="\n")
print("wrote", out, len(text), "chars; children:", len(p1), len(p2))