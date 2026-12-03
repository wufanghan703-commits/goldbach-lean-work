/-
The deep minor-arc integral is the (weighted) binary Goldbach mass.

`∫₀¹ (Σ_{k≤n} w k e(k t))² e(-n t) dt = Σ_{p+q=n} w p · w q`,

i.e. the full circle-method identity: the `n`-th Fourier coefficient of the
squared exponential sum is the weighted count of prime pairs summing to `n`.
Since `deepMinor n` is the same integral restricted to the complement of the
wide arcs, this exhibits the antispike task as a *minor-arc* statement about
the binary Goldbach mass.

Self-contained: only `Mathlib` plus the local `P3GrhAntispike` definitions.
-/
import Mathlib
import P3GrhAntispike

namespace AntispikeShiftTransfer

noncomputable section

open scoped BigOperators

/-! ## The exponential `E` as a group character -/

/-- `E x = exp (2 π i x)` in the standard form. -/
lemma E_eq (x : ℝ) : E x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  simp only [E]
  congr 1
  push_cast
  ring

/-- Additivity of the characters. -/
lemma E_mul_E (x y : ℝ) : E x * E y = E (x + y) := by
  simp only [E, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Continuity of `E`. -/
lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

/-- The triple product appearing in the squared amplitude. -/
lemma E_triple (p q n : ℕ) (t : ℝ) :
    E ((p : ℝ) * t) * E ((q : ℝ) * t) * E (-(n : ℝ) * t) =
      E (((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ)) : ℝ) * t) := by
  rw [E_mul_E, E_mul_E]
  congr 1
  push_cast
  ring

/-! ## Orthogonality -/

/-- `∫₀¹ e^{2πi m x} dx` is `1` for `m = 0` and `0` otherwise. -/
theorem integral_E_mul_int (m : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1, E ((m : ℝ) * x)) = if m = 0 then 1 else 0 := by
  have hfun : (fun x : ℝ => E ((m : ℝ) * x))
      = fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x) := by
    funext x
    rw [E_eq]
    congr 1
    push_cast
    ring
  rw [hfun]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) hI) hmc
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) with hcdef
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h_ofReal : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h_lin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := h_ofReal.const_mul c
      have h_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * 1)) x := h_lin.cexp
      have h_div := h_exp.div_const c
      convert h_div using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume 0 1 := by
      have hcont : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ)) := by fun_prop
      exact hcont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have hc_eq : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [hcdef]
        ring
      rw [hc_eq]
      push_cast
      simpa using Complex.exp_int_mul_two_pi_mul_I m
    have hc0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [hc1, hc0]
    simp [hm]

/-! ## Sums of interval-integrable functions -/

/-- Integrability of a finite pointwise sum. -/
theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, g i x) MeasureTheory.volume (0 : ℝ) 1 := by
  have hs := IntervalIntegrable.sum s (fun i hi => h i hi)
  convert hs using 1
  ext x
  simp only [Finset.sum_apply]

/-- The integral of a finite sum is the sum of the integrals. -/
theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, g i x := by
  classical
  revert h
  refine Finset.induction_on (motive := fun t => (∀ i ∈ t,
      IntervalIntegrable (g i) MeasureTheory.volume (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, ∑ i ∈ t, g i x) = ∑ i ∈ t, ∫ x in (0 : ℝ)..1, g i x) s ?_ ?_
  · intro _
    simp
  · intro a t ha ih h
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (h a (Finset.mem_insert_self a t))
      (intervalIntegrable_finset_sum t g (fun i hi => h i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-! ## The Goldbach mass -/

/-- Weighted number of prime pairs summing to `n`. -/
def goldbachMass (n : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (n + 1), (w p : ℂ) * (w (n - p) : ℂ)

/-- The integrand of the `n`-th coefficient, written as a double sum. -/
private lemma f_eq_double_sum (n : ℕ) (t : ℝ) :
    f n t = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
      ((w p : ℂ) * (w q : ℂ)) *
        E (((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ)) : ℝ) * t) := by
  rw [f, S, pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  rw [show (w p : ℂ) * E ((p : ℝ) * t) * ((w q : ℂ) * E ((q : ℝ) * t)) *
        E (-(n : ℝ) * t)
      = ((w p : ℂ) * (w q : ℂ)) * (E ((p : ℝ) * t) * E ((q : ℝ) * t) *
        E (-(n : ℝ) * t)) by ring]
  rw [E_triple]

/-- **Circle-method identity**: the `n`-th Fourier coefficient of `|S|²` is the
weighted binary Goldbach mass. -/
theorem integral_f_eq_goldbachMass (n : ℕ) :
    (∫ t in (0 : ℝ)..1, f n t) = goldbachMass n := by
  classical
  set F : ℕ → ℕ → ℝ → ℂ := fun p q t =>
    ((w p : ℂ) * (w q : ℂ)) *
      E (((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ)) : ℝ) * t) with hF
  have hcont : ∀ p q, Continuous (F p q) := by
    intro p q
    rw [hF]
    have hlin : Continuous fun t : ℝ => (((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ)) : ℝ) * t) :=
      continuous_const.mul continuous_id
    exact continuous_const.mul (continuous_E.comp hlin)
  have hint : ∀ p q, IntervalIntegrable (F p q) MeasureTheory.volume (0 : ℝ) 1 :=
    fun p q => (hcont p q).intervalIntegrable _ _
  have hfun : (fun t : ℝ => f n t) = fun t : ℝ =>
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), F p q t := by
    funext t
    exact f_eq_double_sum n t
  rw [hfun]
  have hstep : (∫ t in (0 : ℝ)..1,
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), F p q t)
      = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          ∫ t in (0 : ℝ)..1, F p q t := by
    rw [intervalIntegral_finset_sum (Finset.range (n + 1))
      (fun p t => ∑ q ∈ Finset.range (n + 1), F p q t)
      (fun p _ => intervalIntegrable_finset_sum _ _ (fun q _ => hint p q))]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact intervalIntegral_finset_sum _ _ (fun q _ => hint p q)
  rw [hstep]
  have hterm : ∀ p q : ℕ,
      (∫ t in (0 : ℝ)..1, F p q t)
        = ((w p : ℂ) * (w q : ℂ)) * (if p + q = n then 1 else 0) := by
    intro p q
    rw [hF]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [integral_E_mul_int]
    by_cases hpq : p + q = n
    · have hm : ((p : ℤ) + (q : ℤ) - (n : ℤ)) = 0 := by omega
      rw [if_pos hm, if_pos hpq]
    · have hm : ((p : ℤ) + (q : ℤ) - (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hm, if_neg hpq]
  simp only [hterm]
  -- now: double sum of `w p * w q * if p+q = n`
  rw [goldbachMass]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  have hsubmem : n - p ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single (n - p)]
  · rw [if_pos (by omega : p + (n - p) = n)]
    ring
  · intro q hq hqne
    have hpq : p + q ≠ n := by
      intro h
      apply hqne
      omega
    rw [if_neg hpq]
    ring
  · intro hnot
    exact absurd hsubmem hnot

end

end AntispikeShiftTransfer
