import Mathlib

theorem Conjectures.Cuts.Cutfb8c9d71c1bef02355cc8046 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ (500005000000000 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (500005000000000 : ℝ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (500005000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
