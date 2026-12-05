import Mathlib

theorem Conjectures.Cuts.Cut5c4a1528349d772047b750ac 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → x1 ≤ (5050000000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → (5050000000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5050000000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
