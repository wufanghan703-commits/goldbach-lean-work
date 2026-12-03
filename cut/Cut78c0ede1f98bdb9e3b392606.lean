import Mathlib

-- T2 split at 1000000
-- child 1: x4 ≤ x5 且 x5 ≤ 1000000
-- child 2: 1000000 ≤ x5

theorem Conjectures.Cuts.Cut78c0ede1f98bdb9e3b392606
    (h₁ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x5 ≤ 1000000 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5))
    (h₂ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∀ (x5 : ℕ), 1000000 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) := by
  refine fun a1 hc1 hc2 => ?_
  rcases (h₁ a1 hc1 hc2) with ⟨K₁, hK₁⟩
  refine ⟨max K₁ 1000000, ?_⟩
  intro x5 hx5
  rcases le_total x5 1000000 with h | h
  · exact hK₁ x5 (le_trans (le_max_left _ _) hx5) h
  · exact h₂ a1 hc1 hc2 x5 h
