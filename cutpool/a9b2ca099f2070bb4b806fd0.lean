import Mathlib

theorem Conjectures.Cuts.Cuta9b2ca099f2070bb4b806fd0 
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ (54 : ℕ) → ∑ x10 ∈ Finset.Ico (x3 / (2 : ℕ) + (1 : ℕ)) (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (54 : ℕ) < x1 → ∑ x10 ∈ Finset.Ico (x3 / (2 : ℕ) + (1 : ℕ)) (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.Ico (x3 / (2 : ℕ) + (1 : ℕ)) (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ((2 : ℝ) * ↑x1.totient) ≤ ↑x3 / ((1680 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6
  by_cases hx : x1 ≤ (54 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 (lt_of_not_ge hx)
