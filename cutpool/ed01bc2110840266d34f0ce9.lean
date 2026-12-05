import Mathlib

theorem Conjectures.Cuts.Cuted01bc2110840266d34f0ce9 
    (hA : ∀ (x1 : ℝ), (99999999999999 : ℝ) < x1 → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (5000050000000000000 : ℝ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (99999999999999 : ℝ) < x1 → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (5000050000000000000 : ℝ) < x1 → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (99999999999999 : ℝ) < x1 → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (5000050000000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
