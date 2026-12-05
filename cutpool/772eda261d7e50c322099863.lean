import Mathlib

theorem Conjectures.Cuts.Cut772eda261d7e50c322099863 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 ≤ (5005000000000 : ℝ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → (5005000000000 : ℝ) < x1 → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5005000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
