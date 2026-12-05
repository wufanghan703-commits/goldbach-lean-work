import Mathlib

theorem Conjectures.Cuts.Cut75a9244d2cfbb2f46f5db6b7 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (5000050000000000000 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (5000050000000000000 : ℝ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5000050000000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
