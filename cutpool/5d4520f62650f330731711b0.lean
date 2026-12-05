import Mathlib

theorem Conjectures.Cuts.Cut5d4520f62650f330731711b0 
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x1 ≤ (54 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x10) / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 - (94 / 100 : ℝ) * √↑x3 / ↑x1.totient)
    (hB : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (54 : ℕ) < x1 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x10) / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 - (94 / 100 : ℝ) * √↑x3 / ↑x1.totient) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - (∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x10) / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 - (94 / 100 : ℝ) * √↑x3 / ↑x1.totient := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  by_cases hx : x1 ≤ (54 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 (lt_of_not_ge hx)
