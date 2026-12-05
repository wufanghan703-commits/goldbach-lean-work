import Mathlib

theorem Conjectures.Cuts.Cutb36b10faaacd3eb712512f75 
    (hA : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → x1 ≤ (68 : ℕ) → -((2 : ℝ) * √↑x3) ≤ ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient)
    (hB : ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → (68 : ℕ) < x1 → -((2 : ℝ) * √↑x3) ≤ ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient) :
    ∀ (x1 x2 x3 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → (1024 : ℕ) ∣ x3 - (8000000000 : ℕ) → -((2 : ℝ) * √↑x3) ≤ ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases hx : x1 ≤ (68 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (lt_of_not_ge hx)
