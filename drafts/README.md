# Drafts

Ready-to-fire cut split drafts (2 premises each, assembly proof included, guard-clean, compiled against Mathlib fc4f59e).

| draft | target gap | points | status |
|---|---|---|---|
| Cut05538635585ccba812113101.lean | L-goldbach-dyadic-exception-little-o-sqrt | 708 | waiting for the cut freeze to lift |
| Cutb63e813c1903ce6849a26db6.lean | L-goldbach-dyn-ultrashort-restricted-hit | 994 | waiting |
| Cut45272f3891783e5f79426682.lean | L-goldbach-linnik-five-unconditional | 668 | waiting |
| Cut5a2e132400fe3b12e771d3a1.lean | L-goldbach-fixed-shift-sextic-goldbach | 303 | waiting |
| archive/Cut77bfd9c0dc3d1aef6136e537.lean | L-goldbach-linnik-six-unconditional | 625 | **obsolete**: the gap is now proved on main (`LinnikSixUnconditional.lean`, 510 B) |

The module key is `sha256("goldbach\n" + gap.statement)[:24]`; the desk assigns a fresh random key at claim time,
so the theorem name must be regenerated from `.git/goldbach-lease.json` (see `fire_split.py`).
