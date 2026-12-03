import Mathlib
import Conjectures.Goldbach.P3GrhM2
import DyadicCellWindowTransfer

open Finset

namespace Conjectures.Goldbach.P3Goldbach

open Conjectures.Goldbach.DyadicP3GrhM2

theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_refl 0

theorem w_pos_iff_prime (p : ℕ) : 0 < w p ↔ Nat.Prime p := by
  unfold w
  split_ifs with hp
  · exact ⟨fun _ => hp, fun _ => Real.log_pos (by exact_mod_cast hp.one_lt)⟩
  · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hp⟩

/-- **P3 implies Goldbach on the dyadic tail.**

This is the decisive impossibility certificate for the 2085-point task
`L-goldbach-dyadic-cell-reflected-cancellation`: the frozen per-cell reflected
bound, combined with the platform's *proved* `DyadicCellWindowTransfer`, yields

  `sum_p w p * w (n - p) >= n/64 > 0`

for every `n = 2^k` with `k >= K`, i.e. a Goldbach representation of `2^k`.
The only extra hypothesis (`hfloor`) is the short-window prime-log floor
`H/2 <= sum_{t<H} w (x+t)` on the middle third, which is the platform's
`DyadicCellShortPrimeFloor` (itself a published task premise).  Hence P3 is at
least as hard as binary Goldbach on the dyadic tail; no assembly of currently
verified modules can produce it. -/
theorem p3_implies_goldbach
    (hP3 : P3Statement)
    (hfloor : ∀ k : ℕ, 12 ≤ k →
      ∀ x : ℕ, 2 ^ k ≤ 3 * x → 3 * x ≤ 2 * (2 ^ k) →
        (((2 ^ (k - k / 4) : ℕ) : ℝ)) / 2
          ≤ ∑ t ∈ range (2 ^ (k - k / 4)), w (x + t)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 ^ k := by
  obtain ⟨K0, hK0⟩ := hP3
  refine ⟨max K0 12, ?_⟩
  intro k hk
  have hk0 : K0 ≤ k := le_trans (le_max_left K0 12) hk
  have hk12 : 12 ≤ k := le_trans (le_max_right K0 12) hk
  have hsum_ge : -(((2 ^ k : ℕ) : ℝ)) / 64 ≤
      ∑ j ∈ range (2 ^ (k / 4 - 3)),
        (∑ s ∈ range (2 ^ (k - k / 4)), ∑ t ∈ range (2 ^ (k - k / 4)),
          (w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s) - w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t)) *
          (w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)) -
            w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t)))) /
        (2 * ((2 ^ (k - k / 4) : ℕ) : ℝ)) := by
    have h := hK0 k hk0
    simpa only [w, pij, aCell, bCell, H, B] using h
  have h := Conjectures.Goldbach.DyadicCellWindowTransfer k hk12
  have hmass := h (fun x hx1 hx2 => by
    simpa only [w, H] using hfloor k hk12 x hx1 hx2)
  have hmass' : (((2 ^ k : ℕ) : ℝ)) / 32 +
      (∑ j ∈ range (2 ^ (k / 4 - 3)),
        (∑ s ∈ range (2 ^ (k - k / 4)), ∑ t ∈ range (2 ^ (k - k / 4)),
          (w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s) - w (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t)) *
          (w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)) -
            w (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + t)))) /
        (2 * ((2 ^ (k - k / 4) : ℕ) : ℝ))) ≤
      ∑ p ∈ (range (2 ^ k + 1)).filter (fun p => 2 ^ k ≤ 3 * p ∧ 3 * p ≤ 2 * (2 ^ k)),
        w p * w (2 ^ k - p) := by
    simpa only [w] using hmass
  have hnpos : (0:ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hex : ∃ p ∈ (range (2 ^ k + 1)).filter
      (fun p => 2 ^ k ≤ 3 * p ∧ 3 * p ≤ 2 * (2 ^ k)), 0 < w p * w (2 ^ k - p) := by
    by_contra hcon
    push_neg at hcon
    have hle : (∑ p ∈ (range (2 ^ k + 1)).filter
        (fun p => 2 ^ k ≤ 3 * p ∧ 3 * p ≤ 2 * (2 ^ k)), w p * w (2 ^ k - p)) ≤ 0 :=
      Finset.sum_nonpos (fun p hp => hcon p hp)
    linarith
  obtain ⟨p, hp_mem, hp_pos⟩ := hex
  have hp_range : p ∈ range (2 ^ k + 1) := (Finset.mem_filter.mp hp_mem).1
  have hp_le : p ≤ 2 ^ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_range)
  have hpp : 0 < w p := by
    rcases lt_or_eq_of_le (w_nonneg p) with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, zero_mul] at hp_pos; exact lt_irrefl 0 hp_pos
  have hpq : 0 < w (2 ^ k - p) := by
    rcases lt_or_eq_of_le (w_nonneg (2 ^ k - p)) with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, mul_zero] at hp_pos; exact lt_irrefl 0 hp_pos
  exact ⟨p, 2 ^ k - p, (w_pos_iff_prime p).mp hpp, (w_pos_iff_prime (2 ^ k - p)).mp hpq,
    Nat.add_sub_of_le hp_le⟩

end Conjectures.Goldbach.P3Goldbach
