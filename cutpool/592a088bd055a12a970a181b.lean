import Mathlib

theorem Conjectures.Cuts.Cut592a088bd055a12a970a181b 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (5000000005000000000 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (5000000005000000000 : ℝ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5000000005000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
