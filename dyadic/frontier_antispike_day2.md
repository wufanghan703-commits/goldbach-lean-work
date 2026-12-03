# Antispike task — Day 2 (2026-12-03): the task is the binary Goldbach mass identity

Lease: `L-goldbach-frontier-antispike-shift-transfer` (3320 pts), held 2026-12-02 → 2026-12-09.
Local root: `.tmp/p3char/`; artifacts mirrored under `dyadic/` in this repository.

## What is now machine-checked (Lean 4.36.0, Mathlib `fc4f59e577fe`, no `sorry`)

`FrontierAntispikeMass.lean` (imports the task definitions from
`FrontierAntispikeShiftTransfer.lean`):

```lean
theorem integral_E_mul_int (m : ℤ) :
    (∫ x in (0:ℝ)..1, E ((m:ℝ) * x)) = if m = 0 then 1 else 0        -- orthogonality

theorem integral_f_eq_goldbachMass (n : ℕ) :
    (∫ t in (0:ℝ)..1, f n t) = goldbachMass n
    -- where f n t = (S n w t)^2 * E (-(n:ℝ)*t)
    --       goldbachMass n = ∑ p ∈ range (n+1), w p * w (n - p)
```

`FrontierAntispikeSplit.lean` (imports Mathlib + the two files above):

```lean
theorem continuous_S / continuous_f

theorem integral_f_eq_major_add_deepMinor (n) (hmeas : MeasurableSet (wideArcs n)) :
    (∫ t in (0:ℝ)..1, f n t)
      = (∫ t in (0:ℝ)..1, (wideArcs n).indicator (f n) t) + deepMinor n

theorem deepMinor_eq_goldbachMass_sub_major (n) (hmeas : MeasurableSet (wideArcs n)) :
    deepMinor n
      = goldbachMass n - (∫ t in (0:ℝ)..1, (wideArcs n).indicator (f n) t)

-- the measurability hypothesis is discharged:
lemma measurableSet_wideArcs (n) : MeasurableSet (wideArcs n)
theorem deepMinor_eq_goldbachMass_sub_major' (n) :
    deepMinor n
      = goldbachMass n - (∫ t in (0:ℝ)..1, (wideArcs n).indicator (f n) t)
```

## Provenance: the definitions are the platform's own

The ten `let`-bindings of the frozen statement appear verbatim (same text, same order) in the
platform-verified modules `Conjectures.Goldbach.FrontierDeepMangoldtSwap` (line 297) and
`Conjectures.Goldbach.FrontierUncondDeepSecondMoment` (line 3793):

```lean
let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
  Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
let H := fun n : ℕ => 256 * Q₁ n * Q n
let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧
  |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
let deepCoeff := fun (n m : ℕ) => intervalIntegral
  (fun t => (wideArcs n)ᶜ.indicator (fun u => (S n w u)^2 * E (-(m:ℝ)*u)) t) (0:ℝ) 1 volume
```

Hence the identities above transfer to the platform's own definitions by `dsimp only` (the same
`let`-prefix unfolding used when proving against a frozen task template).

## What this says

* `goldbachMass n = Σ_{p+q=n} Λ(p)Λ(q)` (prime weights `w p = log p`, `w = 0` off primes) —
  the classical circle-method identity for the second Fourier coefficient of `|S|²`.
* `FrontierAntispikeGoldbach.lean` adds the dictionary between the mass and Goldbach:
  ```lean
  lemma goldbachMass_re_nonneg (n) : 0 ≤ (goldbachMass n).re
  theorem goldbachMass_eq_zero_iff (n) :
      goldbachMass n = 0 ↔ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
  ```
  i.e. the mass is nonzero exactly when `n` is a sum of two primes.
* `deepMinor n = mass n − wide-arc part n`, so the frozen task inequality

  `Re (deepMinor n) ≥ −ε n`

  is **exactly** the statement that the deep minor arcs keep (up to `ε n`) the whole
  Goldbach mass, i.e. the wide arcs cannot carry more than `mass n + ε n`.

This is the standard "minor arcs must save the Goldbach mass" reduction; the missing input
(Fejér window transfer / minor-arc lower bound) is the open analytic content, unchanged by
the reduction. It makes the NO-GO dossier explicit: the task is a reformulation of binary
Goldbach's minor-arc estimate, not a smaller independent lemma.

## Reproduce

```powershell
$env:LEAN_PATH = (8 package .lake/build/lib/lean dirs + .tmp/p3char) -join ';'
lean.exe -o $env:TEMP\ant4\P3GrhAntispikeMass.olean .tmp\p3char\P3GrhAntispikeMass.lean   # ~80 s
lean.exe -o $env:TEMP\ant4\P3GrhAntispikeSplit.olean .tmp\p3char\P3GrhAntispikeSplit.lean # ~130 s
```

Toolchain: Lean `leanprover/lean4:v4.36.0`; Mathlib pinned in the platform manifest.

## Day-2 追加：覆盖区平凡性 + NO-GO 草案

- `FrontierAntispikeTrivial.lean`（`P3GrhAntispikeTrivial.lean` 的发布副本）：
  `1 ≤ Q₁ n` 且 `2·H n ≥ n` ⇒ `[0,1]` 的每一点都落在 `q=1, a∈{0,1}` 的弧内 ⇒ `deepMinor n = 0` ⇒ 冻结不等式平凡成立。
  数值上 `H(2^27)/2^27 = 0.711 ≥ 1/2`（覆盖），`H(2^28)/2^28 = 0.482 < 1/2`（首次失效）。
- `frontier_antispike_nogo_draft.md`：等价刻画、平台已有件/缺口对照、第 7 天释放计划与复现命令。
