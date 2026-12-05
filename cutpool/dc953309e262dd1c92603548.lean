import Mathlib

theorem Conjectures.Cuts.Cutdc953309e262dd1c92603548 
    (hA : ∀ (x1 : ℝ), (9999999999 : ℝ) < x1 → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → x1 ≤ (50005000000000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (hB : ∀ (x1 : ℝ), (9999999999 : ℝ) < x1 → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → (50005000000000 : ℝ) < x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (9999999999 : ℝ) < x1 → (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  by_cases hx : x1 ≤ (50005000000000 : ℝ)
  · exact hA x1 h1 h2 h3 hx
  · exact hB x1 h1 h2 h3 (lt_of_not_ge hx)
