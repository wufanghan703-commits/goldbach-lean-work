import Mathlib
import Conjectures.Goldbach.P3GrhM2
import Conjectures.Goldbach.P3GrhIntegral

open Complex

namespace Conjectures.Goldbach.DyadicP3Cell

open Finset
open Conjectures.Goldbach.DyadicP3GrhM2 (H B pij aCell bCell refSum CellBounds cellDecomp
  P3Statement p3_of_cellBounds)
open Conjectures.Goldbach.DyadicP3Integral (sum_products_eq_integral)

noncomputable section

/-- The frequency map `s ↦ pij k j s` is injective on each window of length `H k`. -/
theorem pij_injOn (k j : ℕ) :
    ∀ s ∈ Finset.range (H k), ∀ t ∈ Finset.range (H k), pij k j s = pij k j t → s = t := by
  intro s _ t _ h
  unfold pij at h
  omega

/-- The diagonal weight sum of a cell is the real part of the amplitude integral. -/
theorem cell_weight_eq_integral_re (k j : ℕ) :
    (∑ s ∈ Finset.range (H k), aCell k j s * bCell k j s)
      = (∫ x in (0 : ℝ)..1,
          (∑ s ∈ Finset.range (H k), (aCell k j s : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (pij k j s : ℂ) * x)) *
          (∑ t ∈ Finset.range (H k), (bCell k j t : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (pij k j t : ℂ) * x)))).re := by
  have hdiag := sum_products_eq_integral (H k) (aCell k j) (bCell k j) (pij k j) (pij_injOn k j)
  have hre : ((∑ s ∈ Finset.range (H k), (aCell k j s : ℂ) * (bCell k j s : ℂ)).re)
      = ∑ s ∈ Finset.range (H k), aCell k j s * bCell k j s := by
    have h1 : (∑ s ∈ Finset.range (H k), (aCell k j s : ℂ) * (bCell k j s : ℂ))
        = ((∑ s ∈ Finset.range (H k), aCell k j s * bCell k j s : ℝ) : ℂ) := by
      push_cast
      simp only [Complex.ofReal_mul]
    rw [h1, Complex.ofReal_re]
  rw [← hre]
  exact congrArg Complex.re hdiag

/-- **Analytic representation of a dyadic cell.**
`refSum = Re ∫ A·B − (Σa)(Σb)/H`, where `A = Σ a_s e(p_s x)`, `B = Σ b_t e(−p_t x)`. -/
theorem refSum_eq_integral (k j : ℕ) (hH : 0 < H k) :
    refSum k j
      = (∫ x in (0 : ℝ)..1,
          (∑ s ∈ Finset.range (H k), (aCell k j s : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (pij k j s : ℂ) * x)) *
          (∑ t ∈ Finset.range (H k), (bCell k j t : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (pij k j t : ℂ) * x)))).re
        - (((∑ s ∈ Finset.range (H k), aCell k j s) *
            (∑ t ∈ Finset.range (H k), bCell k j t)) : ℝ) / (H k : ℝ) := by
  rw [refSum, cellDecomp (aCell k j) (bCell k j) (H k) hH,
    cell_weight_eq_integral_re k j]

/-- The amplitude form of the per-cell major-arc input: the diagonal pairing of the
amplitude integral dominates the mean term up to `H/8`. -/
def AmplitudeInput (k j : ℕ) : Prop :=
  (((∑ s ∈ Finset.range (H k), aCell k j s) *
      (∑ t ∈ Finset.range (H k), bCell k j t)) : ℝ) / ((H k : ℕ) : ℝ)
    ≤ (∫ x in (0 : ℝ)..1,
        (∑ s ∈ Finset.range (H k), (aCell k j s : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (pij k j s : ℂ) * x)) *
        (∑ t ∈ Finset.range (H k), (bCell k j t : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (pij k j t : ℂ) * x)))).re
      + ((H k : ℕ) : ℝ) / 8

/-- Per-cell equivalence: the lower bound `refSum ≥ −H/8` is exactly the amplitude input. -/
theorem cell_bound_iff_amplitude (k j : ℕ) (hH : 0 < H k) :
    (-(((H k : ℕ) : ℝ)) / 8 ≤ refSum k j) ↔ AmplitudeInput k j := by
  rw [AmplitudeInput, refSum_eq_integral k j hH]
  constructor <;> intro h <;> linarith

/-- Whole-window equivalence of the cell bounds and the amplitude inputs. -/
theorem cellBounds_iff_amplitude (k : ℕ) (hH : 0 < H k) :
    CellBounds k ↔ ∀ j, j < B k → AmplitudeInput k j := by
  unfold CellBounds
  constructor
  · intro h j hj
    exact (cell_bound_iff_amplitude k j hH).mp (h j hj)
  · intro h j hj
    exact (cell_bound_iff_amplitude k j hH).mpr (h j hj)

/-- **Main-arc interface.** A uniform amplitude lower bound implies the frozen P3 statement. -/
theorem p3_of_amplitude (h : ∀ k, 12 ≤ k → ∀ j, j < B k → AmplitudeInput k j) : P3Statement := by
  refine p3_of_cellBounds (fun k hk => ?_)
  have hH : 0 < H k := by unfold H; exact pow_pos (by norm_num) _
  exact (cellBounds_iff_amplitude k hH).mpr (h k hk)

end

end Conjectures.Goldbach.DyadicP3Cell
