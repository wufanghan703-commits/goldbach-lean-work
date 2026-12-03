import Mathlib

/-! 拆分证明 / cut decomposition for `L-goldbach-linnik-six-unconditional`.

目标（冻结命题）：参数区间拆分后由两个独立闭前题经平凡装配推出。
-- child 1 zh: 参数限定在小范围（N ≤ (10 : ℕ) ^ 12 →）
-- child 2 zh: 参数限定在大范围（(10 : ℕ) ^ 12 < N →）
-- child 1 en: restricted parameter range (N ≤ (10 : ℕ) ^ 12 →)
-- child 2 en: complementary parameter range ((10 : ℕ) ^ 12 < N →)
-/

theorem Conjectures.Cuts.Cut77bfd9c0dc3d1aef6136e537 (h₁ : (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N ≤ (10 : ℕ) ^ 12 → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1))) (h₂ : (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (10 : ℕ) ^ 12 < N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1))) : (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1)) := by
  obtain ⟨n1, h1⟩ := h₁
  obtain ⟨n2, h2⟩ := h₂
  refine ⟨max n1 n2, ?_⟩
  intro N hN hEven
  by_cases hle : N ≤ (10 : ℕ) ^ 12
  · exact h1 N (le_trans (le_max_left _ _) hN) hle hEven
  · exact h2 N (le_trans (le_max_right _ _) hN) (not_le.mp hle) hEven
