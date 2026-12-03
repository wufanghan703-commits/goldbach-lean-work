import Mathlib

-- T1 split at 1000000
-- child 1: x1 ≤ x2 且 x2 ≤ 1000000
-- child 2: 1000000 ≤ x2

theorem Conjectures.Cuts.Cut630f3d7105fcc77342e32b40
    (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 → (1000 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x5 ≤ x6))
    (h₂ : (∀ (x2 : ℕ), 1000000 ≤ x2 → (1000 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x5 ≤ x6)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x5 ≤ x6) := by
  rcases h₁ with ⟨K₁, hK₁⟩
  refine ⟨max K₁ 1000000, ?_⟩
  intro x2 hx2
  rcases le_total x2 1000000 with h | h
  · exact hK₁ x2 (le_trans (le_max_left _ _) hx2) h
  · exact h₂ x2 h
