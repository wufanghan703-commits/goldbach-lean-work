import Mathlib
import Conjectures.Goldbach.P3GrhM2

namespace Conjectures.Goldbach.DyadicP3Lag

open Finset
open Conjectures.Goldbach.DyadicP3GrhM2 (H B pij aCell bCell refSum cellDecomp CellBounds P3Statement p3_of_cellBounds)

/-- Reindexing lemma: summing `g (H - d)` over `d ∈ [1, H)` is the same as summing `g k`
over `k ∈ [1, H)`. -/
theorem sum_Ico_sub_reflect (H : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ Finset.Ico 1 H, g (H - d)) = ∑ k ∈ Finset.Ico 1 H, g k := by
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH
    simp
  · have h1 : (∑ d ∈ Finset.Ico 1 H, g (H - d))
        = ∑ i ∈ Finset.range (H - 1), g ((H - 1) - i) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < H - 1 := Finset.mem_range.mp hi
      congr 1
      omega
    have h2 : (∑ k ∈ Finset.Ico 1 H, g k) = ∑ i ∈ Finset.range (H - 1), g (i + 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      congr 1
      omega
    rw [h1, h2]
    have h5 : (∑ i ∈ Finset.range (H - 1), g ((H - 1) - i))
        = ∑ i ∈ Finset.range (H - 1), g (((H - 1) - 1 - i) + 1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < H - 1 := Finset.mem_range.mp hi
      congr 1
      omega
    rw [h5]
    exact Finset.sum_range_reflect (fun j => g (j + 1)) (H - 1)

/-- The lag (difference) decomposition of a symmetric kernel: a full double sum equals
twice the sum over positive lags `t - s`. -/
theorem lag_decomp_general (H : ℕ) (f : ℕ → ℕ → ℝ)
    (hsym : ∀ s t, f s t = f t s) (hdiag : ∀ s, f s s = 0) :
    (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, f s t)
      = 2 * ∑ d ∈ Finset.Ico 1 H, ∑ s ∈ Finset.range (H - d), f s (s + d) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rcases Nat.eq_zero_or_pos H with hH | hH
    · subst hH
      have hI : Finset.Ico 1 1 = (∅ : Finset ℕ) := by simp
      rw [hI]
      simp [hdiag]
    · have hsplit : (∑ s ∈ Finset.range (H + 1), ∑ t ∈ Finset.range (H + 1), f s t)
          = (∑ s ∈ Finset.range (H + 1), ∑ t ∈ Finset.range H, f s t)
            + ∑ s ∈ Finset.range (H + 1), f s H := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_range_succ]
      have hrow : (∑ s ∈ Finset.range (H + 1), ∑ t ∈ Finset.range H, f s t)
          = (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, f s t)
            + ∑ t ∈ Finset.range H, f H t := by
        rw [Finset.sum_range_succ]
      have hcol : (∑ s ∈ Finset.range (H + 1), f s H)
          = (∑ s ∈ Finset.range H, f s H) + f H H := by
        rw [Finset.sum_range_succ]
      have hsymH : (∑ t ∈ Finset.range H, f H t) = ∑ s ∈ Finset.range H, f s H := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        exact hsym H t
      have hcross : (∑ s ∈ Finset.range (H + 1), ∑ t ∈ Finset.range (H + 1), f s t)
          = (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, f s t)
            + 2 * ∑ s ∈ Finset.range H, f s H := by
        rw [hsplit, hrow, hcol, hsymH, hdiag H]
        ring
      have hcombine : (∑ k ∈ Finset.Ico 1 H, f k H) + f 0 H = ∑ k ∈ Finset.range H, f k H := by
        have hins : (Finset.range H) = insert 0 (Finset.Ico 1 H) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hins, Finset.sum_insert (by simp)]
        ring
      have hlag : (∑ d ∈ Finset.Ico 1 (H + 1), ∑ s ∈ Finset.range (H + 1 - d), f s (s + d))
          = (∑ d ∈ Finset.Ico 1 H, ∑ s ∈ Finset.range (H - d), f s (s + d))
            + ∑ s ∈ Finset.range H, f s H := by
        rw [Finset.sum_Ico_succ_top hH]
        have hterm : ∀ d ∈ Finset.Ico 1 H,
            (∑ s ∈ Finset.range (H + 1 - d), f s (s + d))
              = (∑ s ∈ Finset.range (H - d), f s (s + d)) + f (H - d) H := by
          intro d hd
          have hd' : d ≤ H := by
            have := Finset.mem_Ico.mp hd
            omega
          have hsub : H + 1 - d = (H - d) + 1 := by omega
          rw [hsub, Finset.sum_range_succ]
          have hlast : (H - d) + d = H := by omega
          rw [hlast]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have htop : (∑ s ∈ Finset.range (H + 1 - H), f s (s + H)) = f 0 H := by
          rw [show H + 1 - H = 1 by omega, Finset.sum_range_one]
          simp
        rw [htop]
        have hrefl : (∑ d ∈ Finset.Ico 1 H, f (H - d) H) = ∑ k ∈ Finset.Ico 1 H, f k H :=
          sum_Ico_sub_reflect H (fun k => f k H)
        rw [hrefl]
        linarith [hcombine]
      rw [hcross, ih, hlag]
      ring

/-- Pointwise splitting of a real number into its positive and negative parts. -/
theorem eq_pos_part_sub_neg_part (x : ℝ) : x = max 0 x - max 0 (-x) := by
  by_cases h : 0 ≤ x
  · rw [max_eq_right h, max_eq_left (by linarith : -x ≤ 0), sub_zero]
  · rw [max_eq_left (by linarith : x ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ -x),
      zero_sub, neg_neg]

/-- Splitting a sum into its positive and negative parts. -/
theorem sum_eq_pos_part_sub_neg_part {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) = (∑ i ∈ s, max 0 (f i)) - ∑ i ∈ s, max 0 (-(f i)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => eq_pos_part_sub_neg_part (f i))

/-- The cell kernel: the difference product at offset `d` (with `t = s + d`). -/
noncomputable def cellPair (k j : ℕ) (d s : ℕ) : ℝ :=
  (aCell k j s - aCell k j (s + d)) * (bCell k j s - bCell k j (s + d))

/-- The lag sum of a cell: `Σ_{d ≥ 1} Σ_{s < H-d} (a_s - a_{s+d})(b_s - b_{s+d})`. -/
noncomputable def cellLagSum (k j : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 (H k), ∑ s ∈ Finset.range (H k - d), cellPair k j d s

/-- Aligned part of the lag sum: pairs whose two increments have the same sign. -/
noncomputable def alignedPart (k j : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 (H k), ∑ s ∈ Finset.range (H k - d), max 0 (cellPair k j d s)

/-- Opposed part of the lag sum: pairs whose two increments have opposite signs. -/
noncomputable def opposedPart (k j : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 (H k), ∑ s ∈ Finset.range (H k - d), max 0 (-(cellPair k j d s))

/-- The cell double sum is twice the lag sum (symmetry + vanishing diagonal). -/
theorem cell_double_eq_two_lag (k j : ℕ) :
    (∑ s ∈ Finset.range (H k), ∑ t ∈ Finset.range (H k),
        (aCell k j s - aCell k j t) * (bCell k j s - bCell k j t))
      = 2 * cellLagSum k j := by
  have hsym : ∀ s t, (aCell k j s - aCell k j t) * (bCell k j s - bCell k j t)
      = (aCell k j t - aCell k j s) * (bCell k j t - bCell k j s) := by
    intro s t
    ring
  have hdiag : ∀ s, (aCell k j s - aCell k j s) * (bCell k j s - bCell k j s) = 0 := by
    intro s
    ring
  have h := lag_decomp_general (H k) (fun s t => (aCell k j s - aCell k j t) * (bCell k j s - bCell k j t)) hsym hdiag
  simpa only [cellLagSum, cellPair] using h

/-- `refSum` is the lag sum divided by the window length. -/
theorem refSum_eq_lagSum_div (k j : ℕ) (hH : 0 < H k) :
    refSum k j = cellLagSum k j / (H k : ℝ) := by
  unfold refSum
  rw [cell_double_eq_two_lag]
  have hH' : (H k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hH
  field_simp

/-- Signed decomposition: the lag sum is `aligned - opposed`. -/
theorem cellLagSum_eq_aligned_sub_opposed (k j : ℕ) :
    cellLagSum k j = alignedPart k j - opposedPart k j := by
  unfold cellLagSum alignedPart opposedPart
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun s _ => eq_pos_part_sub_neg_part (cellPair k j d s))

/-- Final signed form: the reflected cell sum is `(aligned - opposed)/H`. -/
theorem refSum_eq_aligned_sub_opposed_div (k j : ℕ) (hH : 0 < H k) :
    refSum k j = (alignedPart k j - opposedPart k j) / (H k : ℝ) := by
  rw [refSum_eq_lagSum_div k j hH, cellLagSum_eq_aligned_sub_opposed]

/-- The window length `H k` is positive from `k ≥ 12` on. -/
theorem H_pos (k : ℕ) (hk : 12 ≤ k) : 0 < H k := by
  unfold Conjectures.Goldbach.DyadicP3GrhM2.H
  exact pow_pos (by norm_num) _

/-- Per-cell reflected bound, rewritten in aligned/opposed form. -/
theorem cell_bound_iff_signed (k j : ℕ) (hH : 0 < H k) :
    -((H k : ℝ)) / 8 ≤ refSum k j ↔
      -(((H k : ℝ)) ^ 2) / 8 ≤ alignedPart k j - opposedPart k j := by
  rw [refSum_eq_aligned_sub_opposed_div k j hH]
  have hp : (0:ℝ) < (H k : ℝ) := by exact_mod_cast hH
  rw [le_div_iff₀ hp]
  constructor <;> intro h <;> nlinarith [h]

/-- `CellBounds` is exactly the family of per-cell aligned/opposed inequalities. -/
theorem cellBounds_iff_signed (k : ℕ) (hk : 12 ≤ k) :
    CellBounds k ↔
      ∀ j : ℕ, j < B k → -(((H k : ℝ)) ^ 2) / 8 ≤ alignedPart k j - opposedPart k j := by
  unfold Conjectures.Goldbach.DyadicP3GrhM2.CellBounds
  have hH : 0 < H k := H_pos k hk
  exact forall_congr' (fun j => imp_congr_right (fun _ => cell_bound_iff_signed k j hH))

/-- **Signed criterion**: P3 follows from per-cell aligned/opposed inequalities. -/
theorem p3_of_signed_cells
    (h : ∀ k : ℕ, 12 ≤ k → ∀ j : ℕ, j < B k →
      -(((H k : ℝ)) ^ 2) / 8 ≤ alignedPart k j - opposedPart k j) : P3Statement := by
  refine Conjectures.Goldbach.DyadicP3GrhM2.p3_of_cellBounds ?_
  intro k hk
  exact (cellBounds_iff_signed k hk).mpr (h k hk)

end Conjectures.Goldbach.DyadicP3Lag
