import Mathlib
import P3GrhAntispike
import P3GrhAntispikeMass
import P3GrhAntispikeSplit

namespace AntispikeShiftTransfer

noncomputable section

open MeasureTheory Set

/-- The wide-arc (major arc) contribution to the circle integral. -/
def major (n : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, (wideArcs n).indicator (f n) t

/-- The unconditional cancellation: `deepMinor = goldbachMass − major`. -/
theorem deepMinor_eq_goldbachMass_sub (n : ℕ) :
    deepMinor n = goldbachMass n - major n := by
  unfold major
  exact deepMinor_eq_goldbachMass_sub_major' n

/-- Per-`n` form: the deep-minor lower bound is the same as the wide-arc contribution
being at most the Goldbach mass plus `e·n`. -/
theorem deepMinor_ge_iff_major_le {n : ℕ} {e : ℝ} (he : 0 ≤ e) :
    -(e * (n : ℝ)) ≤ (deepMinor n).re ↔ (major n).re ≤ (goldbachMass n).re + e * (n : ℝ) := by
  have h : (deepMinor n).re = (goldbachMass n).re - (major n).re := by
    rw [deepMinor_eq_goldbachMass_sub n]
    simp
  constructor <;> intro hh <;> linarith

/-- **Headline form.** The asymptotic deep-minor bound is equivalent to the statement
that the wide-arc contribution never exceeds the Goldbach mass by more than `e·n`. -/
theorem deepMinor_bound_iff_major_bound :
    (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (deepMinor n).re)
      ↔ (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
          (major n).re ≤ (goldbachMass n).re + e * (n : ℝ)) := by
  constructor
  · intro H e he
    obtain ⟨N, hN⟩ := H e he
    refine ⟨N, fun n hn hEven => ?_⟩
    have h1 := hN n hn hEven
    rwa [deepMinor_ge_iff_major_le (n := n) (e := e) (le_of_lt he)] at h1
  · intro H e he
    obtain ⟨N, hN⟩ := H e he
    refine ⟨N, fun n hn hEven => ?_⟩
    have h1 := hN n hn hEven
    rwa [deepMinor_ge_iff_major_le (n := n) (e := e) (le_of_lt he)]

/-- Combining with the moment-based equivalence: the frozen task is equivalent to the
wide-arc/goldbach-mass inequality. -/
theorem frozen_iff_major_bound
    (hmom : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η)) :
    ((∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re)
      ↔ (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
          (major n).re ≤ (goldbachMass n).re + e * (n : ℝ))) := by
  rw [antispike_equiv_of_moment hmom]
  exact deepMinor_bound_iff_major_bound

end

end AntispikeShiftTransfer
