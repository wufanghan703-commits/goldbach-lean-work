import Mathlib

theorem Conjectures.Cuts.Cut6dd9c5671c5150dd94a2badd 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → x1 ≤ (550000000000000000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → (550000000000000000 : ℝ) < x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (550000000000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
