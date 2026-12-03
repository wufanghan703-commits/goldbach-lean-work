import Mathlib
import PLatMoment
import P3GrhAntispike
import P3GrhAntispikeMass
import P3GrhAntispikeSplit
import P3GrhAntispikeMajor

namespace AntispikeShiftTransfer

noncomputable section

/-- The platform's own unconditional second-moment theorem
(`Conjectures.Goldbach.FrontierUncondDeepSecondMoment`, verified on the platform),
restated for our deep Fourier coefficients. -/
theorem platform_moment :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η) := by
  simpa only [w, E, S, Q, Q₁, H, wideArcs, deepCoeff]
    using Conjectures.Goldbach.FrontierUncondDeepSecondMoment

/-- **Unconditional headline.** Using the platform's proved second-moment theorem, the
frozen antispike task is equivalent to: the wide-arc (major-arc) contribution never
exceeds the Goldbach mass by more than `e·n`. -/
theorem frozen_iff_major_bound_uncond :
    ((∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re)
      ↔ (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
          (major n).re ≤ (goldbachMass n).re + e * (n : ℝ))) :=
  frozen_iff_major_bound platform_moment

end

end AntispikeShiftTransfer
