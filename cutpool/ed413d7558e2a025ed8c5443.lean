import Mathlib

theorem Conjectures.Cuts.Cuted413d7558e2a025ed8c5443 
    (hA : ∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (5000000000000000001 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (hB : ∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (5000000000000000001 : ℝ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    ∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5000000000000000001 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
