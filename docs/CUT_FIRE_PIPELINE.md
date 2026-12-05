# Cut fire pipeline (2026-12-04)

The cut channel on the desk is frozen (`takes_cuts: false` for every task, PR #6796
still open).  This directory contains the machinery that is ready to fire the moment
the channel reopens, plus a verified ammunition pool.

## Pieces

| file | role |
| --- | --- |
| `tools/cutwatch.py` | polls `GET /api/tasks` every few seconds; when an *available* cut task appears it claims it, runs `fire_cut.py --submit`, and releases the lease if the assembly fails |
| `tools/fire_cut.py` | reads the frozen statement from `.git/goldbach-lease.json`, splits at `CUT` with `cutsplit`, writes the assembly theorem into the desk-assigned module, compiles it, commits exactly that file and submits |
| `tools/cutsplit.py` | parses a frozen statement into `PREFIX … CUT …` and emits the child statements + assembly term.  `try dsimp only at h₁ h₂` is deliberate: some splits have no `have` prefixes and plain `dsimp` then fails with "made no progress" |
| `tools/cut_prep.py` | **offline** preparation: fetches the frozen statement of a cut task, splits it, writes `<hex>.lean` and compiles it to `<hex>.olean` with a bare `LEAN_PATH`.  Verified files are the ammunition pool |
| `tools/cut_chain.py` | drives `cut_prep.py` over every splittable task found by the catalogue scan |
| `tools/smalltask_watch.py` | polls the catalogue snapshot every 120 s; alerts on any **new non-cut task with ≤400 points** and on any cut task that reports `takes_cuts: true` (channel reopen).  Alerts go to `.tmp/cutscan/ALERT.md` and `small_alerts.jsonl` |

## Ammunition pool (local, not committed)

`.tmp/cutfiles3/` holds 252 compile-verified split files (2500–2700 points each,
`PREFIX`/`BASE` shapes) together with their `.olean`s.  A split is only usable when
the channel reopens *and* the desk hands us that task; if `fire_cut.py` finds no pool
file it falls back to generating the split on the fly.

Five further splittable statements fail with a `rcases` template limitation
(`Expected a function because this term is being applied to the argument …`);
they are blacklisted in `.tmp/cutfiles3/blacklist.json` and are not retried.

## Numbers (2026-12-04 05:00 CST)

- catalogue: 4983 gaps, 1139 cut tasks, `available ≈ 1220`
- scan of the top 1139 cut tasks: 222 unique splittable statements
- verified pool: 252 files (includes earlier samples), 5 blacklisted

## Constraints

- Platform writes go through `python tools/goldbach.py …` only; no public branch or PR.
- GitHub writes follow `ANTI_BAN_RULES`: batch commits, one write at a time, no CI polling.


## 2026-12-06 update: 166-shot pool

- Generator: `splforall.py` (universal-threshold split: pick interior C inside a numeric window taken from hypotheses; premises `x <= C` / `C < x`; assembly `by_cases`).
- 166 of 220 currently available cut tasks in the pool at `.tmp/cutfiles4`; all 166 compile (olean verified) against Lean 4.36.0 + the locked Mathlib manifest.
- Firing path moved to `fire_pool.py`: read lease -> copy pool file to the desk path -> reuse verified olean (compile only if missing) -> commit as `wufanghan703-commits` -> `tools/goldbach.py submit`. Do NOT use `fire_cut.py` for these: it re-splits with the older PREFIX/BASE splitter.
- Selection is done by `cutwatch4/watch.py` (3 s poll, pool-priority, highest points first) and kept alive by the `gb-cutwatch` scheduled task (2 min heartbeat check).

