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

end Conjectures.Goldbach.DyadicP3Integral