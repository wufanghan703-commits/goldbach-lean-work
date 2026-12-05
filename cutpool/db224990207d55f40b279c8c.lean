import Mathlib

theorem Conjectures.Cuts.Cutdb224990207d55f40b279c8c 
    (hA : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → (¬∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → x1 ≤ (54 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3))
    (hB : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → (¬∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (54 : ℕ) < x1 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → (¬∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h1 h2 h3 h4 h5 h6 h7
  by_cases hx : x1 ≤ (54 : ℕ)
  · exact hA x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 hx
  · exact hB x1 x2 x3 h1 h2 h3 h4 h5 h6 h7 (lt_of_not_ge hx)
