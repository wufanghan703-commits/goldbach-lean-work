import Mathlib

theorem Conjectures.Cuts.Cut3585934ace48bb6cbbfede84 
    (hA : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ (68 : ℕ) → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient)
    (hB : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (68 : ℕ) < x1 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient) :
    ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient := by
  intro x1 x2 x3 h1 h2 h3 h4 h5
  by_cases hx : x1 ≤ (68 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 (lt_of_not_ge hx)
