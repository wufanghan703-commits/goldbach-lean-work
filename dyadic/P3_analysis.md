# L-goldbach-dyadic-central-prime-mass — status and the one missing lemma

Claim held on the desk: `L-goldbach-dyadic-central-prime-mass` (2799 points, route `odd-character-interference`),
module `Conjectures.Goldbach.DyadicCentralPrimeMass`, file `lean/Conjectures/Goldbach/DyadicCentralPrimeMass.lean`.

Frozen statement (213 chars):

```
let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, let n : ℕ := 2^k;
c * (n : ℝ) ≤ ∑ p ∈ (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n), w p * w (n-p)
```

`Conjectures.Goldbach.DyadicCellParentAssembly` proves this from three premises:

| premise | module | status |
|---|---|---|
| P1 short prime floor: each block of length H around a centre has prime weight ≥ H/2 | `DyadicCellShortPrimeFloor` | proved (1.9 MB) |
| P2 window transfer: `n/32 + Σ_cells ≤ Σ_central` | `DyadicCellWindowTransfer` | proved (13.7 KB) |
| P3 reflected cancellation: `∃ K, ∀ k ≥ K, -(n)/64 ≤ Σ_{j<B} Σ_{s,t<H} (a j s - a j t)(b j s - b j t)/(2H)` | — | **missing, no file on main (checked 2026-12-01, origin/main 9eaa39e38)** |

## The gap in P3, quantitatively

Write `a_s = w(p_s)`, `b_t = w(n - p_t)` for one cell (centre `n/2 + jH`, window `H`), `Σa, Σb ≈ H/2` by P1.
By the cell identity

```
Σ_{s,t} (a_s - a_t)(b_s - b_t) / (2H) = Σ_s a_s b_s - (Σa)(Σb)/H
```

with `B = n/8` cells the trivial bound gives about `-n/8`, while P3 asks for `-n/64`:
therefore each cell needs

```
Σ_s a_s b_s ≥ 15H/64  ≈ 0.234 H,
```

i.e. a lower bound at 93.75% of the product expectation `(Σa)(Σb)/H ≈ H/4` for the shifted Goldbach
correlation at shift `2jH`. Nothing in the repository implies such a bound
(`DyadicReflectedPrimeTwo` is an exact two-term identity, `DyadicCoarseReflectionBudget` only converts
an assumed primitive-character bound into an **upper** bound on the reflected sum, i.e. the wrong direction).

## Environment

Local Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) plus Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` oleans were restored from network caches on 2026-12-01;
compilation works with a direct `lean -o out.olean` call and `LEAN_PATH` pointing at the eight package
build directories (`import Mathlib` probe: 33.8 s, exit 0).

## Machine-checked consequence (2026-12-01)

`dyadic/P3_goldbach_formal.lean` (348 lines, compiles with Lean 4.36.0 + Mathlib
`fc4f59e5`, 0 `sorry`) contains:

* `cell_identity`, `cell_term`, `mass_forward`, `mass_reflect`, `ab_bound`,
  `central_bound`, `assemble` (the engine of `DyadicCellWindowTransfer`, copied so the
  file is self-contained);
* `theorem p3_and_p1_imply_goldbach`:
  `P1 → P3 → ∀ k ≥ 12, ∃ q, Nat.Prime q ∧ Nat.Prime (2^k - q)`.

Proof idea: `DyadicCellWindowTransfer` gives
`n/32 + Σ_j cell_j ≤ Σ_central(n)`, P3 gives `-(n)/64 ≤ Σ_j cell_j`, hence
`Σ_central(n) ≥ n/64 > 0`, so some summand `w q * w (n-q)` is positive, i.e. both are
prime.  P1 is already proved in the repository (`DyadicCellShortPrimeFloor`), so **P3
alone supplies the missing Goldbach input**: proving P3 unconditionally would prove
binary Goldbach for every sufficiently large power of two.  This is the precise sense in
which the 2799-point task `L-goldbach-dyadic-central-prime-mass` is an open problem.

### Quantitative form (updated 2026-12-01)

`dyadic/P3_goldbach_formal.lean` also contains

* `theorem p3_implies_band_mass`:
  `P1 -> P3 -> (forall k >= 12, (2^k)/64 <= sum over the central band of w(q) * w(2^k - q))`

i.e. P3 forces a **positive weighted Goldbach mass** of size at least `n/64` in the
middle band, not merely the existence of one representation.  Since the singular series
predicts central mass of size about `n/4`, this is a weak-but-real lower bound --- and it
is exactly the kind of bound that is out of reach today: for `n = 2^k` it implies binary
Goldbach on that subsequence.  Any unconditional proof of P3 therefore proves an open
theorem; the only realistic formal route is conditional (GRH + explicit circle-method
inputs), which the platform's unconditional task statement does not accept.
