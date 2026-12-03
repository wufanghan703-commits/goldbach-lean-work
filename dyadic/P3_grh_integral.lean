import Mathlib

open Complex

namespace Conjectures.Goldbach.DyadicP3Integral

/-- `∫₀¹ e^{2πi m x} dx` is `1` for `m = 0` and `0` otherwise (integer frequencies). -/
theorem integral_cexp_two_pi_I_mul_int (m : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x)) =
      if m = 0 then 1 else 0 := by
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
        HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h_ofReal : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h_lin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := h_ofReal.const_mul c
      have h_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ)) * (c * 1)) x := h_lin.cexp
      have h_div := h_exp.div_const c
      convert h_div using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) MeasureTheory.volume 0 1 := by
      have hcont : Continuous fun x : ℝ => Complex.exp (c * (x : ℂ)) := by fun_prop
      exact hcont.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have hc_eq : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [hcdef]; ring
      rw [hc_eq]
      push_cast
      simpa using Complex.exp_int_mul_two_pi_mul_I m
    have hc0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [hc1, hc0]
    simp [hm]

/-- Product of two exponentials at the same frequency, one reflected. -/
theorem exp_mul_exp_neg (u v : ℕ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ) * x)) =
    Complex.exp (2 * Real.pi * Complex.I * (((u : ℤ) - (v : ℤ) : ℤ) : ℂ) * x) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Orthogonality pairing of two unit exponentials: `1` on equal frequencies, `0` otherwise. -/
theorem integral_exp_pair (p q : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * (q : ℂ) * x))) = if p = q then 1 else 0 := by
  have hfun : (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * (q : ℂ) * x)))
      = fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * x) := by
    funext x
    exact exp_mul_exp_neg p q x
  rw [hfun, integral_cexp_two_pi_I_mul_int]
  by_cases h : p = q
  · subst h
    simp
  · have hm : ((p : ℤ) - (q : ℤ)) ≠ 0 := by
      intro hz
      apply h
      have : (p : ℤ) = (q : ℤ) := by omega
      exact_mod_cast this
    simp [h, hm]

/-- Integrability of a finite pointwise sum. -/
theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, f i x) MeasureTheory.volume (0 : ℝ) 1 := by
  have hs := IntervalIntegrable.sum s (fun i hi => h i hi)
  convert hs using 1
  ext x
  simp only [Finset.sum_apply]

/-- The integral of a finite sum of interval-integrable functions is the sum of the integrals. -/
theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  revert h
  refine Finset.induction_on (motive := fun t => (∀ i ∈ t,
      IntervalIntegrable (f i) MeasureTheory.volume (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x in (0 : ℝ)..1, f i x) s ?_ ?_
  · intro _
    simp
  · intro a t ha ih h
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (h a (Finset.mem_insert_self a t))
      (intervalIntegrable_finset_sum t f (fun i hi => h i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- The diagonal sum of a trigonometric cell equals the integral of the squared amplitude. -/
theorem sum_diag_eq_integral (H : ℕ) (F G : ℕ → ℝ → ℂ)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ j, Continuous (G j)) :
    (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∫ x in (0 : ℝ)..1, F i x * G j x)
      = ∫ x in (0 : ℝ)..1, (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x) := by
  classical
  have hprod : ∀ i j, IntervalIntegrable (fun x : ℝ => F i x * G j x) MeasureTheory.volume
      (0 : ℝ) 1 := fun i j => ((hF i).mul (hG j)).intervalIntegrable _ _
  have hfun : (fun x : ℝ => (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x))
      = fun x : ℝ => ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, F i x * G j x := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..)
  have hA : (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∫ x in (0 : ℝ)..1, F i x * G j x)
      = ∑ i ∈ Finset.range H, ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range H, F i x * G j x := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (intervalIntegral_finset_sum (Finset.range H) (fun j x => F i x * G j x)
      (fun j _ => hprod i j)).symm
  have hB : (∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, F i x * G j x)
      = ∑ i ∈ Finset.range H, ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range H, F i x * G j x :=
    intervalIntegral_finset_sum (Finset.range H)
      (fun i x => ∑ j ∈ Finset.range H, F i x * G j x)
      (fun i _ => intervalIntegrable_finset_sum (Finset.range H) (fun j x => F i x * G j x)
        (fun j _ => hprod i j))
  rw [hfun]
  exact hA.trans hB.symm

/-- A weighted diagonal pairing equals the integral of the product of the two amplitudes. -/
theorem sum_products_eq_integral (H : ℕ) (a b : ℕ → ℝ) (p : ℕ → ℕ)
    (hp : ∀ s ∈ Finset.range H, ∀ t ∈ Finset.range H, p s = p t → s = t) :
    (∑ s ∈ Finset.range H, (a s : ℂ) * (b s : ℂ))
      = ∫ x in (0 : ℝ)..1,
          (∑ s ∈ Finset.range H, (a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x)) *
          (∑ t ∈ Finset.range H, (b t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x))) := by
  classical
  set F : ℕ → ℝ → ℂ := fun s x => (a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x) with hFdef
  set G : ℕ → ℝ → ℂ := fun t x => (b t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x)) with hGdef
  have hFc : ∀ s, Continuous (F s) := by
    intro s
    rw [hFdef]
    fun_prop
  have hGc : ∀ t, Continuous (G t) := by
    intro t
    rw [hGdef]
    fun_prop
  have hdiag := sum_diag_eq_integral H F G hFc hGc
  have hpair : ∀ s t : ℕ, (∫ x in (0 : ℝ)..1, F s x * G t x)
      = (a s : ℂ) * (b t : ℂ) * (if p s = p t then 1 else 0) := by
    intro s t
    have h1 : (fun x : ℝ => F s x * G t x)
        = fun x : ℝ => ((a s : ℂ) * (b t : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x) *
            Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x))) := by
      funext x
      simp only [hFdef, hGdef]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_exp_pair]
  have hsum : ∀ s ∈ Finset.range H,
      (∑ t ∈ Finset.range H, (a s : ℂ) * (b t : ℂ) * (if p s = p t then 1 else 0))
        = (a s : ℂ) * (b s : ℂ) := by
    intro s hs
    have hzero : ∀ t ∈ Finset.range H, t ≠ s →
        (a s : ℂ) * (b t : ℂ) * (if p s = p t then 1 else 0) = 0 := by
      intro t ht hts
      have hne : p s ≠ p t := by
        intro h
        exact hts (hp s hs t ht h).symm
      simp [hne]
    have hall : s ∉ Finset.range H →
        (a s : ℂ) * (b s : ℂ) * (if p s = p s then 1 else 0) = 0 := by
      intro h
      exact absurd hs h
    simpa using Finset.sum_eq_single s hzero hall
  calc (∑ s ∈ Finset.range H, (a s : ℂ) * (b s : ℂ))
      = ∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
          (a s : ℂ) * (b t : ℂ) * (if p s = p t then 1 else 0) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          exact (hsum s hs).symm
    _ = ∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, ∫ x in (0 : ℝ)..1, F s x * G t x := by
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
          exact (hpair s t).symm
    _ = ∫ x in (0 : ℝ)..1, (∑ s ∈ Finset.range H, F s x) * (∑ t ∈ Finset.range H, G t x) := hdiag
    _ = ∫ x in (0 : ℝ)..1,
          (∑ s ∈ Finset.range H, (a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x)) *
          (∑ t ∈ Finset.range H, (b t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x))) := by
          simp only [hFdef, hGdef]

end Conjectures.Goldbach.DyadicP3Integral
