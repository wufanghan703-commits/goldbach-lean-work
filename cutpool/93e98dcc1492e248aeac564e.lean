import Mathlib

theorem Conjectures.Cuts.Cut93e98dcc1492e248aeac564e 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ (500005000000000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (500005000000000 : ℝ) < x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (500005000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
