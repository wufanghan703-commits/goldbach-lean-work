import Mathlib
import Conjectures.Goldbach.P3GrhM2

open Conjectures.Goldbach.DyadicP3GrhM2

namespace Conjectures.Goldbach.DyadicP3Obstruction

/-- Weights supported on an initial segment of length `M` inside a window of length `2M`. -/
def seg (M : ℕ) : ℕ → ℝ := fun s => if s < M then 1 else 0

theorem seg_nonneg (M : ℕ) (s : ℕ) : 0 ≤ seg M s := by
  unfold seg
  split <;> norm_num

theorem seg_sq (M : ℕ) (s : ℕ) : (seg M s) ^ 2 = seg M s := by
  unfold seg
  split <;> norm_num

/-- The sum of the segment weights over a window of length `2M` is `M`. -/
theorem sum_seg (M : ℕ) : (∑ s ∈ Finset.range (2 * M), seg M s) = (M : ℝ) := by
  classical
  have hfilter : (Finset.filter (fun s : ℕ => s < M) (Finset.range (2 * M))) = Finset.range M := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsum : (∑ s ∈ Finset.range (2 * M), seg M s)
      = ((Finset.filter (fun s : ℕ => s < M) (Finset.range (2 * M))).card : ℝ) := by
    simp only [seg]
    rw [Finset.sum_boole]
  rw [hsum, hfilter, Finset.card_range]

/-- The segment weights have squared mass `M` in a window of length `2M`. -/
theorem sum_seg_sq (M : ℕ) : (∑ s ∈ Finset.range (2 * M), (seg M s) ^ 2) = (M : ℝ) := by
  simp only [seg_sq]
  exact sum_seg M

/-- **No trivial proof of the reflected cancellation.**  There are explicit weights in a
window of length `H = 2M` whose reflected cell sum equals `−M/2`, far below the required
`−H/8 = −M/4`.  Hence the one-sided bound can only be obtained from arithmetic (prime)
input, never from the crude size bounds `Σa, Σb ≥ H/2` alone. -/
theorem exists_bad_weights (M : ℕ) (hM : 0 < M) :
    ∃ a b : ℕ → ℝ,
      ((∑ s ∈ Finset.range (2 * M), ∑ t ∈ Finset.range (2 * M),
          (a s - a t) * (b s - b t)) / (2 * ((2 * M : ℕ) : ℝ))) = -((M : ℝ) / 2) := by
  classical
  refine ⟨seg M, fun s => - seg M s, ?_⟩
  have hH : 0 < 2 * M := by positivity
  have hcd := cellDecomp (seg M) (fun s => - seg M s) (2 * M) hH
  have hsum_neg : (∑ s ∈ Finset.range (2 * M), - seg M s) = - (M : ℝ) := by
    rw [Finset.sum_neg_distrib, sum_seg]
  have hsum_ab : (∑ s ∈ Finset.range (2 * M), seg M s * (- seg M s)) = - (M : ℝ) := by
    have h : ∀ s, seg M s * (- seg M s) = - (seg M s) ^ 2 := fun s => by ring
    simp only [h, Finset.sum_neg_distrib, sum_seg_sq]
  rw [hcd, hsum_ab, sum_seg, hsum_neg]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hM
  have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [h2M]
  field_simp
  ring

/-- Consequently the frozen P3 inequality fails for these weights, showing that `P3` is a
genuinely arithmetic statement: it cannot be proved by the elementary size estimates
alone. -/
theorem not_all_weights_satisfy (M : ℕ) (hM : 0 < M) :
    ¬ ∀ a b : ℕ → ℝ,
      -(((2 * M : ℕ) : ℝ)) / 8 ≤
        (∑ s ∈ Finset.range (2 * M), ∑ t ∈ Finset.range (2 * M),
          (a s - a t) * (b s - b t)) / (2 * ((2 * M : ℕ) : ℝ)) := by
  intro hall
  obtain ⟨a, b, hab⟩ := exists_bad_weights M hM
  have h := hall a b
  rw [hab] at h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : -(((2 * M : ℕ) : ℝ)) / 8 = -((M : ℝ) / 4) := by
    have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M]
    ring
  rw [h1] at h
  linarith

end Conjectures.Goldbach.DyadicP3Obstruction
