import Mathlib

theorem Conjectures.Cuts.Cut10797a62cd6af1a82d2f6e56 
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (67 : ℕ) < x1 → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x1 ≤ (54 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (67 : ℕ) < x1 → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (54 : ℕ) < x1 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (67 : ℕ) < x1 → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases hx : x1 ≤ (54 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (lt_of_not_ge hx)
