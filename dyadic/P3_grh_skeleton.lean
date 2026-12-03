import Mathlib

noncomputable section

namespace Conjectures.Goldbach.DyadicP3Goldbach

open scoped BigOperators

/-- Prime log weight (same function as the platform statements). -/
def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- **The single analytic input of the GRH route.**

Per cell `j` (a window of length `H` around `n/2 + j*H` and its reflection), the
reflected sum is bounded below by `-H/8`.  This is what the circle method under GRH is
expected to supply: the major-arc main term for the pair count in that window, minus the
product of the two one-dimensional prime masses, is bounded below by `-H/8` uniformly in
`j`.  Everything else is pure summation. -/
def CellBounds (k : ℕ) : Prop :=
  ∀ j : ℕ, j < 2^(k/4 - 3) →
    -(((2 ^ (k - k/4) : ℕ) : ℝ)) / 8 ≤
      (∑ s ∈ Finset.range (2^(k - k/4)), ∑ t ∈ Finset.range (2^(k - k/4)),
        (w (2^k/2 + j*2^(k - k/4) + s) - w (2^k/2 + j*2^(k - k/4) + t))
          * (w (2^k - (2^k/2 + j*2^(k - k/4) + s))
              - w (2^k - (2^k/2 + j*2^(k - k/4) + t))))
      / (2 * ((2 ^ (k - k/4) : ℕ) : ℝ))

/-- The reflected sum over all `B` cells. -/
def CellSum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2^(k/4 - 3)),
    (∑ s ∈ Finset.range (2^(k - k/4)), ∑ t ∈ Finset.range (2^(k - k/4)),
      (w (2^k/2 + j*2^(k - k/4) + s) - w (2^k/2 + j*2^(k - k/4) + t))
        * (w (2^k - (2^k/2 + j*2^(k - k/4) + s))
            - w (2^k - (2^k/2 + j*2^(k - k/4) + t))))
    / (2 * ((2 ^ (k - k/4) : ℕ) : ℝ))

theorem cellSum_ge_of_cellBounds (k : ℕ) (hk : 12 ≤ k) (h : CellBounds k) :
    -(((2 ^ k : ℕ) : ℝ)) / 64 ≤ CellSum k := by
  have hHpos : (0:ℝ) < ((2 ^ (k - k/4) : ℕ) : ℝ) := by positivity
  have hpow : 2^(k/4 - 3) * 2^(k - k/4) = 2^(k - 3) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow8 : 2^(k - 3) * 8 = 2^k := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add]
    congr 1
    omega
  have hBH8 : ((2^(k/4 - 3) * 2^(k - k/4) : ℕ) : ℝ) * 8 = ((2^k : ℕ) : ℝ) := by
    rw [hpow]
    exact_mod_cast hpow8
  have hBcast : ((2^(k/4 - 3) * 2^(k - k/4) : ℕ) : ℝ)
      = ((2^(k/4 - 3) : ℕ) : ℝ) * ((2^(k - k/4) : ℕ) : ℝ) := by
    push_cast
    ring
  have hBH : ((2^(k/4 - 3) : ℕ) : ℝ) * ((2^(k - k/4) : ℕ) : ℝ)
      = ((2^k : ℕ) : ℝ) / 8 := by
    have h := hBH8
    rw [hBcast] at h
    linarith
  have hconst : (∑ _j ∈ Finset.range (2^(k/4 - 3)),
      (-(((2 ^ (k - k/4) : ℕ) : ℝ) / 8)))
      = -(((2 ^ k : ℕ) : ℝ) / 64) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((2^(k/4 - 3) : ℕ) : ℝ) * ((2 ^ (k - k/4) : ℕ) : ℝ) / 8
        = ((2^k : ℕ) : ℝ) / 64 := by
      rw [hBH]; ring
    linarith
  rw [CellSum, neg_div, ← hconst]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [← neg_div]
  exact h j (Finset.mem_range.mp hj)

end Conjectures.Goldbach.DyadicP3Goldbach
