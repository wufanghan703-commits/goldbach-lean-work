import Mathlib

theorem Conjectures.Cuts.Cut825b27be4b7289aa20ded7b7 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (550000000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → (550000000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (550000000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
