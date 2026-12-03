import Mathlib
import Conjectures.Goldbach.P3GrhIntegral

open Complex

namespace Conjectures.Goldbach.DyadicP3Moment

open Conjectures.Goldbach.DyadicP3Integral

/-- The real part of the amplitude-pair integral commutes with the interval integral. -/
theorem integral_re_eq (f : ℝ → ℂ) (hf : IntervalIntegrable f MeasureTheory.volume (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, (f x).re) = (∫ x in (0 : ℝ)..1, f x).re := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hf
  simpa only [Complex.reCLM_apply] using h

/-- **Second-moment identity.** For strictly separated frequencies the weighted
diagonal sum of a real weight equals the (real part of the) squared-amplitude integral. -/
theorem integral_amplitude_re (H : ℕ) (a : ℕ → ℝ) (p : ℕ → ℕ)
    (hp : ∀ s ∈ Finset.range H, ∀ t ∈ Finset.range H, p s = p t → s = t) :
    (∫ x in (0 : ℝ)..1,
        (((∑ s ∈ Finset.range H, (a s : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x)) *
          (∑ t ∈ Finset.range H, (a t : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x))))).re)
      = ∑ s ∈ Finset.range H, (a s) ^ 2 := by
  classical
  set F : ℕ → ℝ → ℂ :=
    fun s x => (a s : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p s : ℂ) * x) with hFdef
  set G : ℕ → ℝ → ℂ :=
    fun t x => (a t : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (p t : ℂ) * x)) with hGdef
  have hFc : ∀ s, Continuous (F s) := by
    intro s
    rw [hFdef]
    fun_prop
  have hGc : ∀ t, Continuous (G t) := by
    intro t
    rw [hGdef]
    fun_prop
  have hprod : ∀ i j, IntervalIntegrable (fun x : ℝ => F i x * G j x) MeasureTheory.volume
      (0 : ℝ) 1 := fun i j => ((hFc i).mul (hGc j)).intervalIntegrable _ _
  have hsumInt : IntervalIntegrable
      (fun x : ℝ => ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, F i x * G j x)
      MeasureTheory.volume (0 : ℝ) 1 :=
    intervalIntegrable_finset_sum _ _
      (fun i _ => intervalIntegrable_finset_sum _ _ (fun j _ => hprod i j))
  have hfun : (fun x : ℝ => (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x))
      = fun x : ℝ => ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, F i x * G j x := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum ..)
  have hInt : IntervalIntegrable
      (fun x : ℝ => (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x))
      MeasureTheory.volume (0 : ℝ) 1 := by
    rw [hfun]
    exact hsumInt
  have hcomm := integral_re_eq
    (fun x : ℝ => (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x)) hInt
  have h2 : (∑ s ∈ Finset.range H, (a s : ℂ) * (a s : ℂ))
      = ∫ x in (0 : ℝ)..1,
          (∑ i ∈ Finset.range H, F i x) * (∑ j ∈ Finset.range H, G j x) := by
    rw [hFdef, hGdef]
    exact sum_products_eq_integral H a a p hp
  rw [hcomm, ← h2]
  have hcast : (∑ s ∈ Finset.range H, (a s : ℂ) * (a s : ℂ))
      = ((∑ s ∈ Finset.range H, (a s) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.ofReal_pow]
    ring
  rw [hcast, Complex.ofReal_re]

end Conjectures.Goldbach.DyadicP3Moment
