import Conjectures.Goldbach.P3GrhM2

/-!
# P3 as a statement about the middle-third Goldbach mass

The frozen `dyadic-cell-reflected-cancellation` statement bounds the sum of cell
covariances `Sigma_j (Sigma_{s,t} (a_js - a_jt)(b_js - b_jt))/(2H)` from below by
`-n/64`.

This file records the elementary (analysis-free) identity that turns it into a
statement about the weighted number of Goldbach representations

  `mass k = sum_{j<B} sum_{s<H} w(n/2 + jH + s) * w(n/2 - jH - s)`

namely `sum_j cell_j = mass k - base k`, where
`base k = sum_{j<B} (sum_s a_js)(sum_s b_js)/H` is the product-baseline term.
Hence the frozen inequality is exactly `mass k >= base k - n/64`.
-/

namespace P3Mass

open Finset

/-- The prime log-weight used by the frozen statement. -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Cell width `H = 2^(k - k/4)`. -/
def Hc (k : ℕ) : ℕ := 2 ^ (k - k / 4)

/-- Number of cells `B = 2^(k/4 - 3)`. -/
def Bc (k : ℕ) : ℕ := 2 ^ (k / 4 - 3)

/-- Start of cell `j`. -/
def pidx (k j s : ℕ) : ℕ := 2 ^ k / 2 + j * Hc k + s

/-- `a j s = w (n/2 + jH + s)`. -/
noncomputable def a (k j s : ℕ) : ℝ := w (pidx k j s)

/-- `b j s = w (n - (n/2 + jH + s))`. -/
noncomputable def b (k j s : ℕ) : ℝ := w (2 ^ k - pidx k j s)

/-- The per-cell double sum of the frozen statement. -/
noncomputable def cellDouble (k j : ℕ) : ℝ :=
  ∑ s ∈ range (Hc k), ∑ t ∈ range (Hc k),
    (a k j s - a k j t) * (b k j s - b k j t)

/-- The term bounded in the frozen statement: `cellDouble/(2H)`. -/
noncomputable def cellTerm (k j : ℕ) : ℝ := cellDouble k j / (2 * (Hc k : ℝ))

/-- The left-hand side of the frozen statement. -/
noncomputable def cellTotal (k : ℕ) : ℝ := ∑ j ∈ range (Bc k), cellTerm k j

/-- Weighted Goldbach mass over the middle quarter: `sum_j sum_s a_js b_js`. -/
noncomputable def mass (k : ℕ) : ℝ :=
  ∑ j ∈ range (Bc k), ∑ s ∈ range (Hc k), a k j s * b k j s

/-- Product baseline `sum_j (sum a)(sum b)/H`. -/
noncomputable def base (k : ℕ) : ℝ :=
  ∑ j ∈ range (Bc k),
    ((∑ s ∈ range (Hc k), a k j s) * (∑ s ∈ range (Hc k), b k j s)) / (Hc k : ℝ)

theorem Hc_pos (k : ℕ) : 0 < Hc k := by unfold Hc; positivity

/-- Covariance decomposition of a single cell (the `cellDecomp` identity of
`P3GrhM2`, restated for the frozen cell functions). -/
theorem cell_term_eq_cov (k j : ℕ) :
    cellTerm k j = (∑ s ∈ range (Hc k), a k j s * b k j s)
      - ((∑ s ∈ range (Hc k), a k j s) * (∑ s ∈ range (Hc k), b k j s)) / (Hc k : ℝ) := by
  unfold cellTerm cellDouble
  exact Conjectures.Goldbach.DyadicP3GrhM2.cellDecomp (a k j) (b k j) (Hc k) (Hc_pos k)

/-- **The frozen left-hand side is the Goldbach mass minus its product baseline**:
`sum_j cellTerm = mass - base`. -/
theorem cellTotal_eq_mass_sub_base (k : ℕ) : cellTotal k = mass k - base k := by
  unfold cellTotal mass base
  simp only [cell_term_eq_cov]
  rw [Finset.sum_sub_distrib]

/-- **P3 is exactly a middle-third Goldbach-mass lower bound**:
the frozen inequality holds iff `mass k >= base k - n/64`. -/
theorem p3_iff_mass (k : ℕ) :
    -((2 : ℝ) ^ k) / 64 ≤ cellTotal k ↔ -((2 : ℝ) ^ k) / 64 ≤ mass k - base k := by
  rw [cellTotal_eq_mass_sub_base]

end P3Mass
