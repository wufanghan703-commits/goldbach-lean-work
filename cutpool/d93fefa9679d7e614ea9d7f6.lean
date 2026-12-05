import Mathlib

theorem Conjectures.Cuts.Cutd93fefa9679d7e614ea9d7f6 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → x1 ≤ (55000000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → (55000000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (55000000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
