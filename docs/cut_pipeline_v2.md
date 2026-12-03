# Cut pipeline v2 (2026-12-03)

Tooling that fires re-opened cut tasks end-to-end inside the desk time window.

## Files

- `cut/cutsplit.py` — pure statement splitter/assembly generator. Handles four
  prefix shapes: empty, `∀` binder runs with `→` hypotheses (single or multiple
  bound variables, instance binders `[...]`), `have name : T := e;` definition
  chains, and single antecedent hypotheses such as `(GRH) →`. Statements whose
  witness also occurs in the conclusion are rejected (not splittable this way).
- `cut/fire_cut.py` — reads `.git/goldbach-lease.json`, splits the frozen
  statement at `CUT = 1000000`, writes the assembly theorem into the module and
  file the desk assigned, compiles with `lean.exe` + `LEAN_PATH` over the eight
  pinned package build dirs, commits, and submits through
  `python tools/goldbach.py submit`. Flags: `--compile-only`, `--submit`.
- `cut/cutwatch.py` — polls `/api/tasks`, keeps only `L-goldbach-cut-*` entries
  that are unproved, `takes_cuts`, and have a splittable statement; claims one,
  fires it, restores the worktree, and keeps watching. Failures release the
  lease (`release not_a_fit`) so the task is not held.

## Split

For `∃ K, ∀ m, K ≤ m → rest` the children are

- `child1 = ∃ K, ∀ m, K ≤ m → m ≤ CUT → rest`
- `child2 = ∀ m, CUT ≤ m → rest`

and the assembly takes `max K CUT` with `le_total`. Prefix binders,
hypotheses, `have` chains and antecedent hypotheses are introduced first
(`dsimp only` zeta-reduces `have` chains).

## Verified shapes (compile exit 0)

BASE, PI (single and multi-variable binder, instance binder), HAVE, HAVE+PI,
`(GRH) → have-chain`. One sample rejected for structural reasons (witness in
conclusion).
