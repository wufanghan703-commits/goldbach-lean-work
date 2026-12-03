# P3 verdict: what is proved, what is missing

## Machine-checked (this repo, Lean 4.36, no sorry)

| file | content |
|---|---|
| `P3_grh_m2.lean` | covariance identity, `MajorArcInput`, `P3Statement`, `p3_of_major_arc` |
| `P3_grh_integral.lean` | orthogonality + finite-sum integrals + `sum_products_eq_integral` |
| `P3_grh_cell_integral.lean` | `refSum_eq_integral` |
| `P3_grh_moment.lean` | second-moment identity |
| `P3_grh_obstruction.lean` | `seg`/`-seg` weights give cell sum exactly `-H/4`: crude size bounds cannot prove P3 |
| `P3_grh_lag.lean` | lag rearrangement, aligned/opposed split, `p3_of_signed_cells` |
| `P3_grh_mass.lean` | `cellTotal = mass - base`, so P3 <=> `mass >= base - n/64` |
| `OddChars.lean` | `sum_odd_characters`: odd-character kernel |
| `OddParseval.lean` | `odd_parseval`, `odd_pair_mass`, `expand_square`, `total_energy` |

Reduction chain (all verified): `P3 <= (per-cell aligned-opposed >= -H^2/8) <= (window Goldbach mass >= base - n/64)`.

## Platform modules that already exist (importable, proved)

`CharactersOddParseval`, `OddCharacterMixedMoment`, `CharactersOddKernel`, `ReflectUnitMass`,
`DyadicCellWindowTransfer`, `ReflectionEnergyIdentity`, `DyadicCellMixedDifference`,
`DyadicPrimitiveReflectedForm`, `DyadicCoarseReflectionBudget`, `ReflectedMajorSharpFloor`,
`ReflectedShiftedPairMoment` — the bridge and the major-arc Fourier machinery are in place.

## What is missing (one sentence)

A lower bound of the right order for the major-arc/Fourier coefficient **at the dyadic frequency
`m = N = 2^k`**: the proved machinery (`ReflectedMajorSharpFloor`, `ReflectedShiftedPairMoment`)
covers only the band `m in [2N/3, 3N/4]`, while the dyadic task needs `m = N`. Equivalently, one
needs "Goldbach mass in the middle third >= 0.109 n" for `n = 2^k`, a binary-Goldbach asymptotic
for a sparse individual sequence — beyond GRH-type inputs and beyond sieve lower bounds (parity
obstruction). Numerically true with factor ~1.5 (0.165 vs 0.109), so the statement is plausible,
but no route available on this platform proves it.

## Numerics

`scripts/p3_check.py` (segmented sieve): k = 12..28, every cell covariance positive (~0.32 H),
`mass/n -> 0.1649` (singular series 1.3203 / 8), against the required threshold ~0.109.


## Why no platform route can prove P3 (new, 2026-12-01)

The platform already contains the full circle-method chain, proved:

* ArcMajorFloor: there are c > 0, N0 with c * n <= Re (major n) for even 
 >= N0
  (major arcs of level Q n = (log2 (n+2))^2), and ArcCoefficientSum: major + minor = conv w w n;
* MajorUpperToGoldbach: an eventual upper bound Re (major n) <= conv w w n + e n implies Goldbach
  (via LogCorrelationIff);
* FullGoldbachFromMinor: major floor c n + signed minor saving -(c/2) n + finite checks imply
  Goldbach for every even 
 >= 4.

Thus the only missing input for Goldbach itself is a lower bound on the *minor* arcs, i.e. the open
problem. P3's content is exactly such a lower bound: cellTotal >= -n/64 combined with
DyadicCellWindowTransfer (
/32 + cellTotal <= coprime mass, i.e. mass >= n/64) yields
sum_p w p * w(n-p) > 0 — Goldbach in the dyadic tail. Therefore P3 is *at least as hard as*
binary Goldbach on the dyadic tail, and strictly harder than GRH-type inputs. No assembly of the
existing (proved) modules can produce it; the 2085-point task is a genuine open problem, not an
assembling exercise.

ReflectedMajorSharpFloor at the boundary point N = 3n/4, m = n (band satisfied with equality)
gives Re (major n) >= (2 C2 - eps) n/2 ~ 0.66 n, matching numerically conv w w n / n ~ 0.66
(k = 14,16,18), but combining it with a *lower* bound on mass still requires the missing
minor-arc saving.
