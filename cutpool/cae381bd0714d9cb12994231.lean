import Mathlib

theorem Conjectures.Cuts.Cutcae381bd0714d9cb12994231 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) * √(10 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 ≤ (5000000000005 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) * √(10 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → (5000000000005 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) * √(10 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5000000000005 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
