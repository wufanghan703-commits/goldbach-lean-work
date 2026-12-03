# Where P3 (DyadicCellReflectedCancellation, 2085 pts) actually stops

Frozen statement (verbatim from the lease):

```
theorem ... : ∃ K, ∀ k ≥ K,
  let n := 2^k; H := 2^(k-k/4); B := 2^(k/4-3)
  let p j t := n/2 + j*H + t
  let a j t := w (p j t); b j t := w (n - p j t)      -- w = log(p) on primes, 0 else
  -(n:ℝ)/64 ≤ Σ_{j<B} (Σ_{s,t<H} (a j s - a j t)*(b j s - b j t)) / (2*H)
```

## 1. What is machine-checked here

`P3GrhM2.cellDecomp` (M2) rewrites each cell:

```
Σ_{s,t}(a_s - a_t)(b_s - b_t) / (2H) = Σ_s a_s b_s - (Σ_s a_s)(Σ_s b_s)/H
```

so the per-cell sum is the **covariance** of the two prime-mass sequences.
`P3GrhLag` then proves the lag form
`refSum = (Σ_{d≥1} Σ_{s<H-d} (a_s-a_{s+d})(b_s-b_{s+d}))/H = (aligned - opposed)/H`
and the criterion `p3_of_signed_cells`: if `aligned - opposed ≥ -H²/8` for every
cell, P3 holds.

## 2. Why it cannot be closed by size arguments

* `Σ_s a_s b_s ≥ 0` is the only universal lower bound; the subtraction term is
  `≈ H` per cell (PNT: `Σ_s a_s ≈ Σ_s b_s ≈ H`), so the trivial per-cell bound is
  `≈ -H`, i.e. `-n/8` after summing over `B` cells — eight times weaker than the
  required `-n/64`.
* `P3_grh_obstruction.lean` makes this quantitative: an explicit weight family
  (`seg` / `-seg`) gives a cell sum exactly `-H/4`, so no estimate using only
  `0 ≤ w`, `Σ w ≈ H` can work.
* Independently, the platform's own `DyadicCellWindowTransfer` converts the
  required bound into
  `Σ_{p: n≤3p≤2n} w p · w(n-p) ≥ n/64`
  (middle-third weighted Goldbach mass), by the same `n/32` transfer.

## 3. The open input

What is left is exactly a **binary-Goldbach correlation lower bound in a dyadic
window**: for each `n = 2^k`, the weighted number of pairs `(p, n-p)` with both
parts prime and both in `[n/2, n/2+n/8)` must be at least `7/8` of the product
bound `(Σ a)(Σ b)/H ≈ H` per cell.

Expected size of `Σ_s a_s b_s` in a cell of width `H = n^{3/4}` is
`H·𝔖(n)·(1 + o(1))` with `𝔖(2^k) ≈ 1.32 > 7/8`, so the statement is *true*, but
its proof requires the asymptotic formula for Goldbach representations in a
short window — beyond GRH and beyond the circle method for individual `n`.

The platform's `odd-character-interference` route packages this as
`CharactersOddParseval` + `DyadicPrimitiveReflectedForm` + `DyadicCoarseReflectionBudget`
(a GRH-conditional character-sum budget) + `PairErrors*` + `FiniteSingularProductLower`.
Those modules are importable and supply the whole character-theoretic skeleton;
the decisive inequality above is still missing from them.

## 4. Consequence

P3 is not a formalization gap: it is a Goldbach-strength analytic statement.
Machine-checked reductions (`P3GrhSkel`, `P3GrhM2`, `P3GrhCellIntegral`,
`P3GrhLag`, `P3GrhObstruction`) mean that *any* future proof of the window
Goldbach asymptotic immediately yields the 2085-point theorem by filling
`MajorArcInput` / `aligned - opposed ≥ -H²/8`.


## 5. The odd-character Parseval bridge (now machine-checked)

dyadic/OddChars.lean + dyadic/OddParseval.lean formalize, for any modulus 

with NeZero n and any  : (ZMod n)ˣ → ℝ:

`
Σ_{χ : DirichletCharacter ℂ n} [χ(-1) = -1] · (Σ_a f(a)χ(a)) · (Σ_b f(b)χ(b⁻¹))
  = (φ(n)/2) · (Σ_a f(a)² - Σ_a f(a)f(-a))
`

built on DirichletCharacter.sum_characters_eq (orthogonality), the split
Σ_χ = Σ_{χ even} + Σ_{χ odd}, the bijection χ ↦ χ·ψ₀ between even and odd
characters, and the kernel identity Σ_{χ odd} χ(x) = (φ/2)([x = 1] - [x = -1])
(sum_odd_characters, sum_odd_indicator).

Because  is real-valued, Σ_b f(b)χ(b⁻¹) = conj(Σ_b f(b)χ(b)), so this is the
energy identity

`
Σ_{χ odd} ‖Σ_a f(a)χ(a)‖²  =  (φ(n)/2) · (Σ_a f(a)² - Σ_a f(a)f(-a)),
`

and hence (the pair-mass form, also machine-checked as odd_pair_mass), for

 = 2^k and  the log-weight of primes in (n/2 - H, n/2 + H),

`
P(n) := Σ_p w(p) w(n-p)  =  Σ_p w(p)²  -  (2/φ(n)) · Σ_{χ odd} ‖S(χ)‖².
`

This is the exact bridge the odd-character-interference route needs: the cell
covariance lower bound ≥ -n/64 becomes a statement that the odd-character
average (2/φ)Σ_{χ odd}‖S(χ)‖² stays ≤ Σ_p w(p)² - n/64. What is still missing
is an *upper* bound for that average at conductor 
 = 2^k — GRH-type bounds on
S(χ) exist in the platform (DyadicPrimitiveReflectedForm,
DyadicCoarseReflectionBudget) but the required numerical inequality is precisely
the window Goldbach asymptotic of section 3.

## 6. Numerical verification of the frozen inequality

scripts/p3_check.py evaluates the frozen expression directly (segmented sieve
of the two mirror windows [n/2 + jH, n/2 + (j+1)H) and (n/2 - (j+1)H, n/2 - jH],
log-weights on primes, covariance per cell):

| k | H | B | total/(2H) | bound -n/64 | mass/n |
|---|---|---|---|---|---|
| 12 | 5.12e2 | 1 | +0.021 | -6.40e1 | 0.1273 |
| 16 | 4.10e3 | 2 | +0.309 | -1.02e3 | 0.1613 |
| 20 | 3.28e4 | 4 | +0.653 | -1.64e4 | 0.1655 |
| 24 | 2.62e5 | 8 | +1.285 | -2.62e5 | 0.1651 |
| 28 | 2.10e6 | 16 | +2.555 | -4.19e6 | 0.1649 |

Every cell has **positive** covariance Sigma_s a_s b_s - (Sigma a)(Sigma b)/H ~~ 0.32 H
(the singular series factor SS(2^k) = prod_{p|n}(...) ~~ 1.3203, so
mass ~~ H * SS and mass/n -> SS/8 ~~ 0.165), while the inequality only asks for
> -n/64. The statement is therefore true with a margin of about six orders of
magnitude at k = 28; what is missing is the *asymptotic*, not the inequality.

## 7. P3 = the Goldbach mass statement, machine-checked

dyadic/P3_grh_mass.lean closes the elementary part of the reduction: with the
frozen w, H, B, ,  it defines

`
cellTotal k = sum_{j<B} (sum_{s,t<H} (a_js - a_jt)(b_js - b_jt))/(2H)
mass k      = sum_{j<B} sum_{s<H} a_js b_js        -- weighted Goldbach pairs in the middle quarter
base k      = sum_{j<B} (sum_s a_js)(sum_s b_js)/H  -- product baseline
`

and proves cellTotal k = mass k - base k (cellTotal_eq_mass_sub_base) and hence

`
p3_iff_mass : -n/64 <= cellTotal k  <->  -n/64 <= mass k - base k.
`

Numerically ase k ~~ n/8 and mass k ~~ 0.165 n (table in section 6), so the
frozen inequality asks for mass >= 0.109 n: about two thirds of the true
asymptotic value.  It is therefore a genuine lower bound for binary Goldbach
representations in a short dyadic window, not a formal artefact.

### Why the GRH-window modules on the platform do not close it

The importable modules GrhWindowsWindow / GrhWindowsShort give, under GRH,
|sum_{u<n<=v} Lambda(n)chi(n) - (v-u)/phi(q)| <= C sqrt(v) log^2(2qv) for
residue classes; in our window (-u = H = n^{3/4}, height 
) the error is
sqrt(n) log^2 n, which for large k is still much larger than the per-character
main term H/phi(q) once summed over the phi(n)/2 odd characters.  Concretely,
the pointwise route gives an energy bound of size 
 log^4 n, while the Parseval
identity of section 5 allows only sum_p w(p)^2 = O(n^{3/4} log n);
the large-sieve route gives E <= (1 + N/q) sum f^2 with N ~~ q ~~ n, again
no gain.  The odd-character average needs square-root cancellation over the
special set of odd characters mod 2^k, which is exactly the binary Goldbach
asymptotic in the window.


## 8. 奇特征能量 / 全特征能量（Lean 已验证，2026-12-01）

dyadic/OddChars.lean + dyadic/OddParseval.lean（均 exit=0，无 sorry）形式化：

* sum_odd_characters：Σ_{χ odd} χ x = (φ(n)/2)([x=1] − [x=−1])；
* odd_parseval：Σ_{χ odd} (Σ_a f a χ a)(Σ_b f b χ b⁻¹) = (φ/2)(Σ_a f(a)² − Σ_a f(a) f(−a))；
* odd_pair_mass：反演形式 Σ_a f(a) f(−a) = Σ_a f(a)² − (2/φ)·Σ_{χ odd} |Σ_a f a χ a|²
  —— **奇特征能量越小，反射（Goldbach）质量越大**，这就是任务 route「odd-character-interference」的字面含义；
* expand_square、total_energy：Σ_{全部 χ} |Σ_a f a χ a|² = φ(n)·Σ_a f(a)²（纯正交性）。

结论：反射质量和任意「点态特征界」无关；若每个奇特征和都 ≤ B，则反射质量 ≥ Σ f² − (2/φ)·#{χ odd}·B² = Σ f² − B²（此处 #odd = φ/2）。要在窗口上得到 ≥ 0.109n，需要 B² ≤ Σ f² − 0.109n ≈ (0.1649 − 0.109)n，即 **B = O(√n)**：比平坦界（√(φ·Σf²) ≈ 1.43√n）只紧 1.4 倍，但仍意味着逐特征窗口和达平方根级抵消——Pólya–Vinogradov 级别的输入，超出当前 GRH 窗口模块所能提供的逐特征点态界（见 §7）。

## 9. 最终判定（2026-12-01，机器验证证书）

* dyadic/P3_implies_goldbach.lean（exit=0，460 s，无 sorry）：P3Statement + 短窗口素数对下界 ⇒ 每个足够大的 2^k 是两个素数之和。
* 短窗口下界正是平台**已证且可 import** 的 Conjectures.Goldbach.DyadicCellShortPrimeFloor 的结论；桥是同样可 import 的 Conjectures.Goldbach.DyadicCellWindowTransfer（verified-imports.json 共 6173 个模块，两者均在列）。
* 因此 P3 与 dyadic 尾段二元 Goldbach 等难：仅靠平台已验证模块无法证明，任何此类 PR 都会在 #goldbach-check 失败。
* 详见 dyadic/P3_declaration.md。
