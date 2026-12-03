/-
Splitting the `n`-th Fourier coefficient into wide-arc and deep minor-arc parts.

Combined with `integral_f_eq_goldbachMass`, this identifies the deep minor-arc
integral as (weighted Goldbach mass) minus (the wide-arc contribution).
-/
import Mathlib
import P3GrhAntispike
import P3GrhAntispikeMass

namespace AntispikeShiftTransfer

noncomputable section

open scoped BigOperators
open MeasureTheory

/-- The finite exponential sum is continuous. -/
lemma continuous_S (n : ℕ) (u : ℕ → ℝ) : Continuous (S n u) := by
  unfold S
  refine continuous_finsetSum _ (fun k _ => ?_)
  have hlin : Continuous fun t : ℝ => (k : ℝ) * t := continuous_const.mul continuous_id
  exact continuous_const.mul (continuous_E.comp hlin)

/-- The reflection kernel is continuous. -/
lemma continuous_f (n : ℕ) : Continuous (f n) := by
  unfold f
  have hlin : Continuous fun t : ℝ => -(n : ℝ) * t := continuous_const.mul continuous_id
  exact ((continuous_S n w).pow 2).mul (continuous_E.comp hlin)

/-- **Decomposition**: full coefficient = wide-arc part + deep minor-arc part. -/
theorem integral_f_eq_major_add_deepMinor (n : ℕ) (hmeas : MeasurableSet (wideArcs n)) :
    (∫ t in (0 : ℝ)..1, f n t)
      = (∫ t in (0 : ℝ)..1, (wideArcs n).indicator (f n) t) + deepMinor n := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hfi : Integrable (f n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (continuous_f n).integrableOn_Ioc
  unfold deepMinor
  rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01,
    intervalIntegral.integral_of_le h01]
  rw [integral_indicator hmeas, integral_indicator hmeas.compl]
  exact (integral_add_compl hmeas hfi).symm

/-- **Deep minor part = Goldbach mass − wide-arc part.** -/
theorem deepMinor_eq_goldbachMass_sub_major (n : ℕ) (hmeas : MeasurableSet (wideArcs n)) :
    deepMinor n
      = goldbachMass n - (∫ t in (0 : ℝ)..1, (wideArcs n).indicator (f n) t) := by
  have h2 : deepMinor n + (∫ t in (0 : ℝ)..1, (wideArcs n).indicator (f n) t)
      = ∫ t in (0 : ℝ)..1, f n t := by
    rw [integral_f_eq_major_add_deepMinor n hmeas]
    ring
  rw [eq_sub_iff_add_eq, h2, integral_f_eq_goldbachMass]

/-- The wide arcs are measurable (countable union of measurable pieces). -/
lemma measurableSet_wideArcs (n : ℕ) : MeasurableSet (wideArcs n) := by
  have h : wideArcs n = ⋃ (q : ℕ) (a : ℕ), {t : ℝ |
      1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    ext t
    simp only [wideArcs, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases hc : 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
        = {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, _, _, _, h5⟩
        exact h5
      · intro h5
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h5⟩
    rw [hset]
    have hm : Measurable fun t : ℝ => |t - (a : ℝ) / (q : ℝ)| :=
      (continuous_id.sub continuous_const).abs.measurable
    exact hm measurableSet_Iic
  · have hset : {t : ℝ | 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, h4, _⟩
      exact hc ⟨h1, h2, h3, h4⟩
    rw [hset]
    exact MeasurableSet.empty

/-- Decomposition with no measurability hypothesis. -/
theorem deepMinor_eq_goldbachMass_sub_major' (n : ℕ) :
    deepMinor n
      = goldbachMass n - (∫ t in (0 : ℝ)..1, (wideArcs n).indicator (f n) t) :=
  deepMinor_eq_goldbachMass_sub_major n (measurableSet_wideArcs n)

end

end AntispikeShiftTransfer
