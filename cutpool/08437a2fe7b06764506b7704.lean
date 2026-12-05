import Mathlib

theorem Conjectures.Cuts.Cut08437a2fe7b06764506b7704 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < Chebyshev.psi x1 - x1 → x1 ≤ (5050000000000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < Chebyshev.psi x1 - x1 → (5050000000000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < Chebyshev.psi x1 - x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (5050000000000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
