# Day-1 status — antispike workstream A (2026-12-03)

Lease: `L-goldbach-frontier-antispike-shift-transfer` (3320 pts) held by `wufangsihan-bit`
until 2026-12-09 (user-set one-week window). Not releasing early.

## Machine-checked (this line)

`dyadic/FrontierAntispikeShiftTransfer.lean` — 7 theorems, 0 `sorry`,
Lean 4.36.0 + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| theorem | content |
|---|---|
| `optimal_weight` | best nonnegative weights for a linear target under an `L²` budget |
| `exists_weights_of_moment` | moment hypothesis ⇒ admissible weights with one-sided bound |
| `antispike_of_transfer` | frozen statement = moment + `TransferInput` |
| `frozen_of_deepMinor_bound` | `Re deepMinor ≥ −(e/2)n` ⇒ frozen statement (`ω ≡ 0`) |
| `deepMinor_bound_of_frozen_moment` | frozen statement + moment ⇒ `Re deepMinor ≥ −en` |
| `antispike_equiv_of_moment` | **the two are equivalent** under the platform moment bound |

Consequence: the "weight layer" the task asks for adds no strength. Under
`FrontierUncondDeepSecondMoment` (proved on the platform), the frozen task is
equivalent to the single analytic bound `Re deepMinor n ≥ −e·n`.

## What would actually close it

1. Circle-method decomposition `R(n) = ∫_{major} + ∫_{minor}` with the major part
   computable and `|∫_{minor}| ≤ e·n`.  The minor part is the L² mass of
   `S(α) = Σ_{k≤n} Λ(k)e(kα)` on the union of the complement arcs.
2. Known partial result on the platform: `AdaptiveMinorNegativeTail` gives a
   constant-level floor `−(3/4)n` with exceptional set `|D| ≤ C X^{4/7}` for a
   *different* arc family (`r·Q/(qn)` with `Q=(log₂(n+2))²`), not `H/(qn)` with
   `H=256⌊n^{1/3}⌋log²n`.
3. For `n ≲ 10^20` the major arcs of this task already cover `[0,1]`, so
   `deepMinor = 0` there; the content is entirely the large-`n` regime.

## Next (until day 7)

- [ ] machine-check the decomposition `deepMinor = goldbachMass − majorPart`
- [ ] attempt a self-contained constant-level transfer (`−(C)n` for our arcs)
- [ ] keep `hunter` + `newtask_watch` up; react to any reuse hint
- [ ] day-7 release with NO-GO evidence if no progress

## Build

```bash
./scripts/reproduce_antispike.sh /path/to/goldbach-proofs/lean /path/to/checkout
# → ok: 6 theorems, 0 sorry   (7 as of 2026-12-03)
```
