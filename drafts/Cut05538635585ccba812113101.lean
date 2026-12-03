import Mathlib

-- 参数区间拆分：小范围（≤10^12）与尾部（>10^12）
-- child 1 zh: 该命题在参数不超过 10^12 时的情形
-- child 1 en: the statement restricted to parameter values at most 10^12
-- child 2 zh: 该命题在参数大于 10^12 时的情形
-- child 2 en: the statement restricted to parameter values above 10^12

theorem Conjectures.Cuts.Cut05538635585ccba812113101
    (h₁ : let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → X ≤ (10:ℕ)^12 → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ))
    (h₂ : let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (10:ℕ)^12 < X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) :
    let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ) := by
  dsimp only; intro ε hε; obtain ⟨a, ha⟩ := h₁ ε hε; obtain ⟨b, hb⟩ := h₂ ε hε; refine ⟨max a b, ?_⟩; intro X hX; by_cases h : X ≤ (10:ℕ)^12; exact ha X (le_trans (le_max_left _ _) hX) h; exact hb X (le_trans (le_max_right _ _) hX) (not_le.mp h)
