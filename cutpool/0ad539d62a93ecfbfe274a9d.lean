import Mathlib

theorem Conjectures.Cuts.Cut0ad539d62a93ecfbfe274a9d 
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x1 ≤ (27 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (hB : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (27 : ℕ) < x1 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3 := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8
  by_cases hx : x1 ≤ (27 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 h8 (lt_of_not_ge hx)
