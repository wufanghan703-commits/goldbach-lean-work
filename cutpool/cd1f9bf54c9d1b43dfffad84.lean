import Mathlib

theorem Conjectures.Cuts.Cutcd1f9bf54c9d1b43dfffad84 
    (hA : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ x2 + x2 → x1 ≤ (20 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ x2 + x2 → (20 : ℕ) < x1 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (11 : ℕ) ≤ x1 → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ x2 + x2 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  by_cases hx : x1 ≤ (20 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 (lt_of_not_ge hx)
