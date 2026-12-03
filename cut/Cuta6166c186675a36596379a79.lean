import Mathlib

-- T1 split at 1000000
-- child 1: x1 ≤ x2 且 x2 ≤ 1000000
-- child 2: 1000000 ≤ x2

theorem Conjectures.Cuts.Cuta6166c186675a36596379a79
    (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ¬x2 % (12 : ℕ) = (4 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)))
    (h₂ : (∀ (x2 : ℕ), 1000000 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ¬x2 % (12 : ℕ) = (4 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ¬x2 % (12 : ℕ) = (4 : ℕ) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x7 ∧ |(↑x7 : ℤ) + (↑x8 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  rcases h₁ with ⟨K₁, hK₁⟩
  refine ⟨max K₁ 1000000, ?_⟩
  intro x2 hx2
  rcases le_total x2 1000000 with h | h
  · exact hK₁ x2 (le_trans (le_max_left _ _) hx2) h
  · exact h₂ x2 h
