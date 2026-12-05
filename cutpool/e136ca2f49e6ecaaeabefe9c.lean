import Mathlib

theorem Conjectures.Cuts.Cute136ca2f49e6ecaaeabefe9c 
    (hA : ∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → x3 ≤ (5000000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3)
    (hB : ∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → (5000000000000 : ℕ) < x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3) :
    ∀ (x1 x2 x3 : ℕ), (5 : ℕ) < x1 → x1 ≤ (100 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (13 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ 1.745 * √↑x3 := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases hx : x3 ≤ (5000000000000 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (lt_of_not_ge hx)
