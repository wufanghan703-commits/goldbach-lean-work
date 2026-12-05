import Mathlib

theorem Conjectures.Cuts.Cutd01ea712b82c5962ce2d67a1 
    (hA : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x1 ≤ (68 : ℕ) → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (68 : ℕ) < x1 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → -(∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) ≤ ↑x3 / ((6720 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5
  by_cases hx : x1 ≤ (68 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 (lt_of_not_ge hx)
