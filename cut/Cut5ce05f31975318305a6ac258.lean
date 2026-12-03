import Mathlib

-- T1 split at 1000000
-- child 1: x1 ≤ x2 且 x2 ≤ 1000000
-- child 2: 1000000 ≤ x2

theorem Conjectures.Cuts.Cut5ce05f31975318305a6ac258
    (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (2 : ℕ) ∧ x2 < (x2 - x5).minFac ^ (3 : ℕ) ∧ (x2 - x5).minFac ^ (8 : ℕ) < x2 ^ (3 : ℕ)}.card ≤ (13 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card))
    (h₂ : (∀ (x2 : ℕ), 1000000 ≤ x2 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (2 : ℕ) ∧ x2 < (x2 - x5).minFac ^ (3 : ℕ) ∧ (x2 - x5).minFac ^ (8 : ℕ) < x2 ^ (3 : ℕ)}.card ≤ (13 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (2 : ℕ) ∧ x2 < (x2 - x5).minFac ^ (3 : ℕ) ∧ (x2 - x5).minFac ^ (8 : ℕ) < x2 ^ (3 : ℕ)}.card ≤ (13 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card) := by
  rcases h₁ with ⟨K₁, hK₁⟩
  refine ⟨max K₁ 1000000, ?_⟩
  intro x2 hx2
  rcases le_total x2 1000000 with h | h
  · exact hK₁ x2 (le_trans (le_max_left _ _) hx2) h
  · exact h₂ x2 h
