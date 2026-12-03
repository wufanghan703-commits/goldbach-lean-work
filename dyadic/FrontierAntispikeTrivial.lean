import Mathlib
import P3GrhAntispike

namespace AntispikeShiftTransfer

noncomputable section

open MeasureTheory Set

/-- If the truncation contains `q = 1` and the arcs are at least half of the circle,
then every point of `[0,1]` lies in an arc (the arcs at `q = 1`, `a = 0` or `1`). -/
lemma mem_wideArcs_of_Icc {n : ℕ} (hQ : 1 ≤ Q₁ n) (hH : n ≤ 2 * H n) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ∈ wideArcs n := by
  unfold wideArcs
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [Q₁] at hQ
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h2 : (n : ℝ) ≤ 2 * (H n : ℝ) := by exact_mod_cast hH
  have hhalf : (1 : ℝ) / 2 ≤ (H n : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnp]
    linarith
  rcases le_total t (1 / 2) with ht | ht
  · refine ⟨1, 0, by norm_num, hQ, by norm_num, by decide, ?_⟩
    push_cast
    simp only [zero_div, sub_zero, one_mul]
    rw [abs_of_nonneg h0]
    exact le_trans ht hhalf
  · refine ⟨1, 1, by norm_num, hQ, by norm_num, by decide, ?_⟩
    push_cast
    simp only [one_div, inv_one, one_mul]
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hle : 1 - t ≤ 1 / 2 := by linarith
    exact le_trans hle hhalf

/-- If the arcs cover `[0,1]`, the deep minor term vanishes identically. -/
theorem deepMinor_eq_zero_of_cover {n : ℕ} (hQ : 1 ≤ Q₁ n) (hH : n ≤ 2 * H n) :
    deepMinor n = 0 := by
  unfold deepMinor
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) (by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      have h := ht
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    have hmem : t ∈ wideArcs n := mem_wideArcs_of_Icc hQ hH ht'.1 ht'.2
    exact Set.indicator_of_notMem (by simpa using hmem : t ∉ (wideArcs n)ᶜ) (f n))]
  simp

/-- Consequently, in the covering range the frozen target inequality holds with `ω = 0`. -/
theorem frozen_holds_of_cover {n : ℕ} (hQ : 1 ≤ Q₁ n) (hH : n ≤ 2 * H n) {e : ℝ}
    (he : 0 ≤ e) : (deepMinor n).re ≥ -(e * n) := by
  rw [deepMinor_eq_zero_of_cover hQ hH]
  simp only [Complex.zero_re]
  have : (0 : ℝ) ≤ e * (n : ℝ) := mul_nonneg he (by positivity)
  linarith

end

end AntispikeShiftTransfer
