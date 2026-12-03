/-
The weighted Goldbach mass detects prime pairs: it is nonnegative and vanishes
exactly when `n` is not a sum of two primes.
-/
import Mathlib
import P3GrhAntispike
import P3GrhAntispikeMass

namespace AntispikeShiftTransfer

noncomputable section

open scoped BigOperators

/-- `w` at a prime is `log p`. -/
lemma w_eq_log_of_prime {p : ℕ} (hp : Nat.Prime p) : w p = Real.log (p : ℝ) := by
  unfold w
  rw [if_pos hp]

/-- `w` is nonnegative. -/
lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  by_cases hk : Nat.Prime k
  · rw [if_pos hk]
    exact Real.log_nonneg (by exact_mod_cast hk.one_le)
  · rw [if_neg hk]

/-- `w` is positive at primes. -/
lemma w_pos_of_prime {p : ℕ} (hp : Nat.Prime p) : 0 < w p := by
  rw [w_eq_log_of_prime hp]
  exact Real.log_pos (by exact_mod_cast hp.one_lt)

/-- Real part of the mass as a sum of nonnegative terms. -/
lemma goldbachMass_re_eq (n : ℕ) :
    (goldbachMass n).re
      = ∑ p ∈ Finset.range (n + 1),
          w p * (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0) := by
  unfold goldbachMass
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.mul_re]
  simp [w]

/-- The mass is nonnegative. -/
lemma goldbachMass_re_nonneg (n : ℕ) : 0 ≤ (goldbachMass n).re := by
  rw [goldbachMass_re_eq]
  refine Finset.sum_nonneg (fun p _ => ?_)
  by_cases hp : Nat.Prime (n - p)
  · rw [if_pos hp]
    exact mul_nonneg (w_nonneg p) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  · rw [if_neg hp]
    exact mul_nonneg (w_nonneg p) le_rfl

/-- The mass vanishes exactly when `n` is not a sum of two primes. -/
theorem goldbachMass_re_eq_zero_iff (n : ℕ) :
    (goldbachMass n).re = 0 ↔ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n := by
  rw [goldbachMass_re_eq]
  constructor
  · intro h p q hp hq hpq
    have hnp : n - p = q := by omega
    have hterm : 0 < w p * (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0) := by
      rw [hnp, if_pos hq]
      have hq' : 0 < Real.log ((q : ℕ) : ℝ) := by
        have hqpos := w_pos_of_prime hq
        rwa [w_eq_log_of_prime hq] at hqpos
      exact mul_pos (w_pos_of_prime hp) hq'
    have hmem : p ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    have hnonneg : ∀ r ∈ Finset.range (n + 1),
        0 ≤ w r * (if Nat.Prime (n - r) then Real.log ((n - r : ℕ) : ℝ) else 0) := by
      intro r _
      by_cases hr : Nat.Prime (n - r)
      · rw [if_pos hr]
        exact mul_nonneg (w_nonneg r) (Real.log_nonneg (by exact_mod_cast hr.one_le))
      · rw [if_neg hr]
        exact mul_nonneg (w_nonneg r) le_rfl
    have hle : w p * (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0)
        ≤ ∑ r ∈ Finset.range (n + 1),
            w r * (if Nat.Prime (n - r) then Real.log ((n - r : ℕ) : ℝ) else 0) :=
      Finset.single_le_sum hnonneg hmem
    linarith
  · intro h
    refine Finset.sum_eq_zero (fun p hp => ?_)
    by_cases hnp : Nat.Prime (n - p)
    · have hle : p ≤ n := by
        rw [Finset.mem_range] at hp
        omega
      by_cases hpp : Nat.Prime p
      · have hsum : p + (n - p) = n := by omega
        exact absurd hsum (h p (n - p) hpp hnp)
      · have hw : w p = 0 := by
          unfold w
          rw [if_neg hpp]
        rw [hw]
        ring
    · rw [if_neg hnp]
      ring

/-- The imaginary part of the mass is zero. -/
lemma goldbachMass_im (n : ℕ) : (goldbachMass n).im = 0 := by
  unfold goldbachMass
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  rw [Complex.mul_im]
  simp [w]

/-- The mass is zero exactly when `n` is not a sum of two primes. -/
theorem goldbachMass_eq_zero_iff (n : ℕ) :
    goldbachMass n = 0 ↔ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n := by
  rw [← goldbachMass_re_eq_zero_iff n]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    exact Complex.ext (by simpa using h) (by simpa using goldbachMass_im n)

end

end AntispikeShiftTransfer
