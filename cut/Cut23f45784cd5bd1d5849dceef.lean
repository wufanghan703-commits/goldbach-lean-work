import Mathlib

-- T1 split at 1000000
-- child 1: x1 ≤ x2 且 x2 ≤ 1000000
-- child 2: 1000000 ≤ x2

theorem Conjectures.Cuts.Cut23f45784cd5bd1d5849dceef
    (h₁ : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 → Even x2 → (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)}.card : ℝ)))
    (h₂ : (∀ (x2 : ℕ), 1000000 ≤ x2 → Even x2 → (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)}.card : ℝ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)}.card : ℝ)) := by
  rcases h₁ with ⟨K₁, hK₁⟩
  refine ⟨max K₁ 1000000, ?_⟩
  intro x2 hx2
  rcases le_total x2 1000000 with h | h
  · exact hK₁ x2 (le_trans (le_max_left _ _) hx2) h
  · exact h₂ x2 h
