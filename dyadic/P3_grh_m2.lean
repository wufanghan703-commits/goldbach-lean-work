import Mathlib

set_option maxHeartbeats 2000000

namespace Conjectures.Goldbach.DyadicP3GrhM2

open Finset

noncomputable section

/-- The Mangoldt weight used throughout the dyadic route. -/
def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Window length `H k = 2^(k - k/4)`. -/
def H (k : ℕ) : ℕ := 2 ^ (k - k / 4)

/-- Number of cells `B k = 2^(k/4 - 3)`. -/
def B (k : ℕ) : ℕ := 2 ^ (k / 4 - 3)

/-- Position of the `t`-th point of cell `j`. -/
def pij (k j t : ℕ) : ℕ := 2 ^ k / 2 + j * H k + t

def aCell (k j s : ℕ) : ℝ := w (pij k j s)

def bCell (k j s : ℕ) : ℝ := w (2 ^ k - pij k j s)

/-- The reflected cancellation sum of cell `j`. -/
def refSum (k j : ℕ) : ℝ :=
  ((∑ s ∈ range (H k), ∑ t ∈ range (H k),
      (aCell k j s - aCell k j t) * (bCell k j s - bCell k j t)) : ℝ) / (2 * (H k : ℝ))

/-- The right-hand side of P3. -/
def CellSum (k : ℕ) : ℝ := ∑ j ∈ range (B k), refSum k j

/-- Per-cell lower bound supplied by the circle method. -/
def CellBounds (k : ℕ) : Prop :=
  ∀ j : ℕ, j < B k → -(((H k : ℕ) : ℝ)) / 8 ≤ refSum k j

/-- **M2-a (proved).** The mean-field decomposition of a cell:
`refSum = ∑ a_s b_s − (∑a)(∑b)/H`.

Combinatorially: `∑_{s,t}(a_s - a_t)(b_s - b_t) = 2H ∑_s a_s b_s - 2(∑a)(∑b)`.

This is the hinge of M2: the main-arc analysis supplies `∑ a_s b_s`, the window
prime mass supplies `∑ a`, `∑ b`; the identity converts them into `CellBounds`. -/
theorem cellDecomp (a b : ℕ → ℝ) (Hn : ℕ) (hH : 0 < Hn) :
    ((∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s - a t) * (b s - b t)) : ℝ) / (2 * (Hn : ℝ))
      = (∑ s ∈ range Hn, a s * b s)
        - ((∑ s ∈ range Hn, a s) * (∑ s ∈ range Hn, b s)) / (Hn : ℝ) := by
  have hH' : ((Hn : ℕ) : ℝ) ≠ 0 := by
    have : (Hn : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hH
    exact_mod_cast this
  have hconst : ∀ (f : ℝ), (∑ _t ∈ range Hn, f) = ((Hn : ℕ) : ℝ) * f := by
    intro f
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsq : (∑ s ∈ range Hn, ∑ t ∈ range Hn, a s * b s) = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
    calc (∑ s ∈ range Hn, ∑ t ∈ range Hn, a s * b s)
        = ∑ s ∈ range Hn, ((Hn : ℕ) : ℝ) * (a s * b s) := by
          refine Finset.sum_congr rfl (fun s hs => hconst (a s * b s))
      _ = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
          rw [Finset.mul_sum]
  have hsq2 : (∑ s ∈ range Hn, ∑ t ∈ range Hn, a t * b t) = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
    have hinner : (∑ t ∈ range Hn, a t * b t) = (∑ s ∈ range Hn, a s * b s) := rfl
    calc (∑ s ∈ range Hn, ∑ t ∈ range Hn, a t * b t)
        = ∑ _s ∈ range Hn, (∑ s ∈ range Hn, a s * b s) := by
          refine Finset.sum_congr rfl (fun s hs => hinner)
      _ = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcross : (∑ s ∈ range Hn, ∑ t ∈ range Hn, a s * b t)
      = (∑ s ∈ range Hn, a s) * (∑ t ∈ range Hn, b t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Finset.mul_sum]
  have hcross2 : (∑ s ∈ range Hn, ∑ t ∈ range Hn, a t * b s)
      = (∑ t ∈ range Hn, a t) * (∑ t ∈ range Hn, b t) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mul_sum]
  have hP : (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s * b s - a s * b t))
      = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s)
        - (∑ s ∈ range Hn, a s) * (∑ t ∈ range Hn, b t) := by
    calc (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s * b s - a s * b t))
        = ∑ s ∈ range Hn, ((∑ t ∈ range Hn, a s * b s) - (∑ t ∈ range Hn, a s * b t)) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          rw [Finset.sum_sub_distrib]
      _ = (∑ s ∈ range Hn, ∑ t ∈ range Hn, a s * b s) - (∑ s ∈ range Hn, ∑ t ∈ range Hn, a s * b t) := by
          rw [Finset.sum_sub_distrib]
      _ = ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s)
            - (∑ s ∈ range Hn, a s) * (∑ t ∈ range Hn, b t) := by
          rw [hsq, hcross]
  have hQ : (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a t * b s - a t * b t))
      = (∑ s ∈ range Hn, a s) * (∑ t ∈ range Hn, b t)
        - ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
    calc (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a t * b s - a t * b t))
        = ∑ s ∈ range Hn, ((∑ t ∈ range Hn, a t * b s) - (∑ t ∈ range Hn, a t * b t)) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          rw [Finset.sum_sub_distrib]
      _ = (∑ s ∈ range Hn, ∑ t ∈ range Hn, a t * b s) - (∑ s ∈ range Hn, ∑ t ∈ range Hn, a t * b t) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ s ∈ range Hn, a s) * (∑ t ∈ range Hn, b t)
            - ((Hn : ℕ) : ℝ) * (∑ s ∈ range Hn, a s * b s) := by
          rw [hcross2, hsq2]
  have hsum : (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s - a t) * (b s - b t))
      = (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s * b s - a s * b t))
        - (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a t * b s - a t * b t)) := by
    calc (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s - a t) * (b s - b t))
        = ∑ s ∈ range Hn, ∑ t ∈ range Hn, ((a s * b s - a s * b t) - (a t * b s - a t * b t)) := by
          refine Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun t ht => ?_))
          ring
      _ = ∑ s ∈ range Hn, ((∑ t ∈ range Hn, (a s * b s - a s * b t))
            - (∑ t ∈ range Hn, (a t * b s - a t * b t))) := by
          refine Finset.sum_congr rfl (fun s hs => ?_)
          rw [Finset.sum_sub_distrib]
      _ = (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a s * b s - a s * b t))
            - (∑ s ∈ range Hn, ∑ t ∈ range Hn, (a t * b s - a t * b t)) := by
          rw [Finset.sum_sub_distrib]
  rw [hsum, hP, hQ]
  field_simp
  ring

/-- **M2-b.** Given, per cell, an *upper* bound on the mean-field product
`(∑a)(∑b)/H ≤ ∑ a_s b_s + H/8`, we get `CellBounds`.

The upper bound is what the main-arc / minor-arc analysis provides: the diagonal
pair mass dominates the product of the two window masses. -/
theorem cellBounds_of_mean_upper (k : ℕ) (hH : 0 < H k)
    (hupper : ∀ j : ℕ, j < B k →
      ((∑ s ∈ range (H k), aCell k j s) * (∑ s ∈ range (H k), bCell k j s)) / (H k : ℝ)
        ≤ (∑ s ∈ range (H k), aCell k j s * bCell k j s) + (H k : ℝ) / 8) :
    CellBounds k := by
  intro j hj
  have hd := cellDecomp (aCell k j) (bCell k j) (H k) hH
  have hu := hupper j hj
  have heq : refSum k j = (∑ s ∈ range (H k), aCell k j s * bCell k j s)
      - ((∑ s ∈ range (H k), aCell k j s) * (∑ s ∈ range (H k), bCell k j s)) / (H k : ℝ) :=
    hd
  rw [heq]
  linarith

/-- **M2-c.** Assembling cells gives P3 with the `1/64` constant. -/
theorem cellSum_ge_of_cellBounds (k : ℕ) (hk : 12 ≤ k) (h : CellBounds k) :
    -(((2 ^ k : ℕ) : ℝ)) / 64 ≤ CellSum k := by
  have hpow : (2 : ℕ) ^ (k / 4 - 3) * 2 ^ (k - k / 4) = 2 ^ (k - 3) := by
    rw [← pow_add]; congr 1; omega
  have hpow8 : (2 : ℕ) ^ (k - 3) * 8 = 2 ^ k := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hBH8 : (((2 ^ (k / 4 - 3) * 2 ^ (k - k / 4) : ℕ)) : ℝ) * 8 = (((2 ^ k : ℕ)) : ℝ) := by
    rw [hpow]
    exact_mod_cast hpow8
  have hBcast : (((2 ^ (k / 4 - 3) * 2 ^ (k - k / 4) : ℕ)) : ℝ)
      = (((2 ^ (k / 4 - 3) : ℕ)) : ℝ) * (((2 ^ (k - k / 4) : ℕ)) : ℝ) := by
    push_cast; ring
  have hBH : (((2 ^ (k / 4 - 3) : ℕ)) : ℝ) * (((2 ^ (k - k / 4) : ℕ)) : ℝ)
      = (((2 ^ k : ℕ)) : ℝ) / 8 := by
    have h := hBH8
    rw [hBcast] at h
    linarith
  have hconst : (∑ _j ∈ range (B k), -(((H k : ℕ) : ℝ) / 8)) = -((((2 ^ k : ℕ)) : ℝ) / 64) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hB : (B k : ℕ) = 2 ^ (k / 4 - 3) := rfl
    have hH : (H k : ℕ) = 2 ^ (k - k / 4) := rfl
    rw [hB, hH]
    have : (((2 ^ (k / 4 - 3) : ℕ)) : ℝ) * (((2 ^ (k - k / 4) : ℕ)) : ℝ) / 8
        = (((2 ^ k : ℕ)) : ℝ) / 64 := by
      rw [hBH]; ring
    linarith
  unfold CellSum
  rw [neg_div, ← hconst]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [← neg_div]
  exact h j (Finset.mem_range.mp hj)


/-- The platform's P3 statement (DyadicCellReflectedCancellation), verbatim shape. -/
def P3Statement : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (let n : ℕ := 2 ^ k;
     let H : ℕ := 2 ^ (k - k / 4);
     let B : ℕ := 2 ^ (k / 4 - 3);
     let p : ℕ → ℕ → ℕ := fun (j : ℕ) (t : ℕ) => n / 2 + j * H + t;
     let a : ℕ → ℕ → ℝ := fun (j : ℕ) (t : ℕ) => w (p j t);
     let b : ℕ → ℕ → ℝ := fun (j : ℕ) (t : ℕ) => w (n - p j t);
     -(((n : ℕ) : ℝ)) / 64 ≤
       ∑ j ∈ Finset.range B,
         (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
           (a j s - a j t) * (b j s - b j t)) / (2 * ((H : ℕ) : ℝ)))

/-- The single analytic input of the GRH route: per cell, the mean-field product is at
most the diagonal pair mass plus H/8. This is what a main-arc / minor-arc estimate
supplies (the diagonal mass dominates the product of the two window masses). -/
def MajorArcInput (k : ℕ) : Prop :=
  ∀ j : ℕ, j < B k →
    ((∑ s ∈ range (H k), aCell k j s) * (∑ s ∈ range (H k), bCell k j s)) / (H k : ℝ)
      ≤ (∑ s ∈ range (H k), aCell k j s * bCell k j s) + (H k : ℝ) / 8

theorem cellBounds_of_majorArc (k : ℕ) (h : MajorArcInput k) : CellBounds k := by
  have hH : 0 < H k := by unfold H; exact pow_pos (by norm_num) _
  exact cellBounds_of_mean_upper k hH h

/-- **M3.** Per-cell bounds for all large k give P3. -/
theorem p3_of_cellBounds (hcb : ∀ k : ℕ, 12 ≤ k → CellBounds k) : P3Statement := by
  unfold P3Statement
  refine ⟨12, ?_⟩
  intro k hk
  simpa only [CellSum, refSum, pij, aCell, bCell, H, B] using
    cellSum_ge_of_cellBounds k hk (hcb k hk)


/-- **M4 (interface).** An explicit major-arc estimate for every k ≥ 12 implies P3.
Proving MajorArcInput from ResearchSupport.GRHSource.Main is the remaining
research step (singular series + GRH minor arcs). -/
theorem p3_of_major_arc (h : ∀ k : ℕ, 12 ≤ k → MajorArcInput k) : P3Statement :=
  p3_of_cellBounds (fun k hk => cellBounds_of_majorArc k (h k hk))

end

end Conjectures.Goldbach.DyadicP3GrhM2
