import Mathlib

/-! 拆分证明 / cut decomposition for `L-goldbach-fixed-shift-sextic-goldbach`.

目标（冻结命题）：参数区间拆分后由两个独立闭前题经平凡装配推出。
-- child 1 zh: 参数限定在小范围（n ≤ (10 : ℕ) ^ 6 →）
-- child 2 zh: 参数限定在大范围（(10 : ℕ) ^ 6 < n →）
-- child 1 en: restricted parameter range (n ≤ (10 : ℕ) ^ 6 →)
-- child 2 en: complementary parameter range ((10 : ℕ) ^ 6 < n →)
-/

theorem Conjectures.Cuts.Cut5a2e132400fe3b12e771d3a1 (h₁ : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ (10 : ℕ) ^ 6 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2*n^6)) (h₂ : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (10 : ℕ) ^ 6 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2*n^6)) : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2*n^6) := by
  obtain ⟨n1, h1⟩ := h₁
  obtain ⟨n2, h2⟩ := h₂
  refine ⟨max n1 n2, ?_⟩
  intro n hn
  by_cases hle : n ≤ (10 : ℕ) ^ 6
  · exact h1 n (le_trans (le_max_left _ _) hn) hle
  · exact h2 n (le_trans (le_max_right _ _) hn) (not_le.mp hle)
