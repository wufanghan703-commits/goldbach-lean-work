import Mathlib

-- 参数区间拆分：小范围（≤10^12）与尾部（>10^12）
-- child 1 zh: 该命题在参数不超过 10^12 时的情形
-- child 1 en: the statement restricted to parameter values at most 10^12
-- child 2 zh: 该命题在参数大于 10^12 时的情形
-- child 2 en: the statement restricted to parameter values above 10^12

theorem Conjectures.Cuts.Cut45272f3891783e5f79426682
    (h₁ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N ≤ (10:ℕ)^12 → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1))
    (h₂ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (10:ℕ)^12 < N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1) := by
  obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂; refine ⟨max a b, ?_⟩; intro N hN hev; by_cases h : N ≤ (10:ℕ)^12; exact ha N (le_trans (le_max_left _ _) hN) h hev; exact hb N (le_trans (le_max_right _ _) hN) (not_le.mp h) hev
