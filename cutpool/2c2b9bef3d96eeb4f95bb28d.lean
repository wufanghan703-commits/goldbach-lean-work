import Mathlib

theorem Conjectures.Cuts.Cut2c2b9bef3d96eeb4f95bb28d 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (5000000005000000000 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (5000000005000000000 : ℝ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5000000005000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
