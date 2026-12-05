import Mathlib

theorem Conjectures.Cuts.Cutb5d93e724e331801cf5f4a53 
    (hA : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 ≤ (5500000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1)
    (hB : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → (5500000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (12 : ℕ) ≤ x1 := by
  intro x1 h1 h2
  by_cases hx : x1 ≤ (5500000000000 : ℝ)
  · exact hA x1 h1 h2 hx
  · exact hB x1 h1 h2 (lt_of_not_ge hx)
