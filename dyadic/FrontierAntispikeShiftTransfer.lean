/-
Antispike Shift Transfer — draft (workstream A).

Materialises the ten-`let` prefix of the frozen platform statement
(`L-goldbach-frontier-antispike-shift-transfer`) as definitions, and starts the
weight layer: given the (proved, platform) unconditional second moment
`sum ‖deepCoeff n m‖² ≤ n^{8/3+η}`, construct nonnegative window weights `ω`
with `sum ω² · n^{8/3+η} ≤ ((e/2)n)²` and `sum ω · Re deepCoeff ≥ -(e/2)n`.

Remaining hard core: the Fejér transfer inequality
`sum ω · Re deepCoeff - (e/2)n ≤ Re deepMinor`.
-/
import Mathlib

namespace AntispikeShiftTransfer

noncomputable section

open scoped BigOperators

/-- Prime weight `w k = log k` on primes, `0` elsewhere. -/
def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- `E x = exp (2 π i x)`. -/
def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Finite exponential sum over `[0, n]`. -/
def S (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)

/-- Depth parameter `Q n = (log₂ (n+2))²`. -/
def Q (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

/-- The reflection kernel `(S n w t)² e(-n t)`. -/
def f (n : ℕ) (t : ℝ) : ℂ := (S n w t) ^ 2 * E (-(n : ℝ) * t)

/-- `Q₁ n = ⌊n^{1/3}⌋`. -/
def Q₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- `H n = 256 · Q₁ n · Q n`. -/
def H (n : ℕ) : ℕ := 256 * Q₁ n * Q n

/-- The wide (major) arcs around rationals with denominator `≤ Q₁ n`. -/
def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- Deep minor-arc contribution at `n` itself. -/
def deepMinor (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (f n) t

/-- Deep minor-arc Fourier coefficient at frequency `m`. -/
def deepCoeff (n m : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (wideArcs n)ᶜ.indicator (fun u => (S n w u) ^ 2 * E (-(m : ℝ) * u)) t

/-- Sanity: the `n`-th coefficient is the `deepMinor` integral. -/
theorem deepMinor_eq_deepCoeff (n : ℕ) : deepMinor n = deepCoeff n n := rfl

/-! ## Optimal nonnegative window weights -/

/-- **Optimal weight lemma.** With an `L²` budget `B`, the largest possible
weighted mean of `c` is `-B * sqrt (sum (max 0 (-c))^2)`, and no admissible
nonnegative weight vector does better. -/
theorem optimal_weight (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    (∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ s, (w i) ^ 2) ≤ B ^ 2 ∧
      (∑ i ∈ s, w i * c i) = -(B * Real.sqrt (∑ i ∈ s, (max 0 (-c i)) ^ 2))) ∧
    (∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i) → (∑ i ∈ s, (v i) ^ 2) ≤ B ^ 2 →
      -(B * Real.sqrt (∑ i ∈ s, (max 0 (-c i)) ^ 2)) ≤ ∑ i ∈ s, v i * c i) := by
  classical
  let d : ℕ → ℝ := fun i => max 0 (-c i)
  let R : ℝ := Real.sqrt (∑ i ∈ s, (d i) ^ 2)
  have hd : ∀ i, 0 ≤ d i := fun i => le_max_left _ _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = ∑ i ∈ s, (d i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (d i))
  have hp : ∀ i, d i * c i = -((d i) ^ 2) := by
    intro i
    unfold d
    by_cases h : 0 ≤ -c i
    · rw [max_eq_right h]; ring
    · rw [max_eq_left (le_of_not_ge h)]; ring
  have hsumd : ∑ i ∈ s, d i * c i = -(∑ i ∈ s, (d i) ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_neg_distrib]
  have hRsqrt : Real.sqrt (∑ i ∈ s, (max 0 (-c i)) ^ 2) = R := rfl
  constructor
  · by_cases h0 : R = 0
    · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
      · simpa using sq_nonneg B
      · have hzero : Real.sqrt (∑ i ∈ s, (max 0 (-c i)) ^ 2) = 0 := by
          rw [hRsqrt]; exact h0
        rw [hzero, mul_zero, neg_zero]
        simp
    · refine ⟨fun i => (B / R) * d i, fun i => mul_nonneg (div_nonneg hB hR) (hd i), ?_, ?_⟩
      · have hsq : ∑ i ∈ s, ((B / R) * d i) ^ 2 = (B / R) ^ 2 * ∑ i ∈ s, (d i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hB2 : (B / R) ^ 2 * R ^ 2 = B ^ 2 := by
          field_simp
        rw [hsq, ← hR2, hB2]
      · have hlin : ∑ i ∈ s, (B / R) * d i * c i = (B / R) * ∑ i ∈ s, d i * c i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hval : (B / R) * (-(∑ i ∈ s, (d i) ^ 2)) = -(B * R) := by
          field_simp
          rw [← hR2]
        rw [hlin, hsumd, hRsqrt, hval]
  · intro v hv hnorm
    -- `c i ≥ -d i`, so `Σ v c ≥ -(Σ v d)`, and Cauchy–Schwarz gives `Σ v d ≤ B R`.
    have hc : ∀ i, -d i ≤ c i := by
      intro i
      unfold d
      by_cases h : 0 ≤ -c i
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left (le_of_not_ge h)]; linarith
    have hstep1 : ∑ i ∈ s, v i * (-d i) ≤ ∑ i ∈ s, v i * c i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hv i)
    have hneg : ∑ i ∈ s, v i * (-d i) = -(∑ i ∈ s, v i * d i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hvd_nonneg : 0 ≤ ∑ i ∈ s, v i * d i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hd i)
    have hCS : ∑ i ∈ s, v i * d i ≤ B * R := by
      have h1 : (∑ i ∈ s, v i * d i) ^ 2 ≤ (∑ i ∈ s, (v i) ^ 2) * (∑ i ∈ s, (d i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s v d
      have h2 : (∑ i ∈ s, (v i) ^ 2) * (∑ i ∈ s, (d i) ^ 2)
          ≤ B ^ 2 * (∑ i ∈ s, (d i) ^ 2) :=
        mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun i _ => sq_nonneg (d i))
      have h3 : (∑ i ∈ s, v i * d i) ^ 2 ≤ (B * R) ^ 2 := by
        calc (∑ i ∈ s, v i * d i) ^ 2
            ≤ (∑ i ∈ s, (v i) ^ 2) * (∑ i ∈ s, (d i) ^ 2) := h1
          _ ≤ B ^ 2 * (∑ i ∈ s, (d i) ^ 2) := h2
          _ = (B * R) ^ 2 := by rw [mul_pow, ← hR2]
      have hsqle := sq_le_sq.mp h3
      rwa [abs_of_nonneg hvd_nonneg, abs_of_nonneg (mul_nonneg hB hR)] at hsqle
    rw [hRsqrt]
    linarith [hstep1, hneg, hCS]

/-! ## Weight layer: the moment bound supplies the `L²` budget -/

/-- Given the unconditional second moment on `[n, 2n]`, the optimal weights
satisfy both the `L²` budget and the `-(e/2)n` lower bound. -/
theorem exists_weights_of_moment (n : ℕ) (e η : ℝ) (he : 0 < e) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (hmom : ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η)) :
    ∃ ω : ℕ → ℝ, (∀ m, 0 ≤ ω m) ∧
      (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
        ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
      -(e / 2) * (n : ℝ) ≤ ∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (8 / 3 + η) := Real.rpow_pos_of_pos hnpos _
  have hNne : (n : ℝ) ^ (8 / 3 + η) ≠ 0 := ne_of_gt hNpos
  have hKnonneg : 0 ≤ ((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η) :=
    div_nonneg (sq_nonneg _) (le_of_lt hNpos)
  have hdsq : ∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2
      ≤ (n : ℝ) ^ (8 / 3 + η) := by
    refine le_trans (Finset.sum_le_sum ?_) hmom
    intro m _
    have hle : max 0 (-(deepCoeff n m).re) ≤ |(deepCoeff n m).re| := by
      rcases le_total 0 (deepCoeff n m).re with h | h
      · rw [max_eq_left (by linarith)]
        exact abs_nonneg _
      · rw [max_eq_right (by linarith)]
        exact le_of_eq (abs_of_nonpos h).symm
    have hsq1 : (max 0 (-(deepCoeff n m).re)) ^ 2 ≤ (deepCoeff n m).re ^ 2 := by
      calc (max 0 (-(deepCoeff n m).re)) ^ 2 ≤ |(deepCoeff n m).re| ^ 2 :=
            pow_le_pow_left₀ (le_max_left 0 _) hle 2
        _ = (deepCoeff n m).re ^ 2 := sq_abs _
    have hsq2 : (deepCoeff n m).re ^ 2 ≤ ‖deepCoeff n m‖ ^ 2 := by
      have h1 := Complex.sq_norm (deepCoeff n m)
      have h2 := Complex.normSq_apply (deepCoeff n m)
      nlinarith [sq_nonneg (deepCoeff n m).im]
    linarith
  obtain ⟨hw, _huniv⟩ :=
    optimal_weight (Finset.Icc n (2 * n)) (fun (m : ℕ) => (deepCoeff n m).re)
      (Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η))) (Real.sqrt_nonneg _)
  obtain ⟨ω, hω0, hωL2, hωval⟩ := hw
  have hB2 : Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η)) ^ 2
      = ((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η) := Real.sq_sqrt hKnonneg
  have hL2 : (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
      ≤ ((e / 2) * (n : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hωL2 (le_of_lt hNpos)
    calc (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
        ≤ Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η)) ^ 2
            * (n : ℝ) ^ (8 / 3 + η) := h1
      _ = ((e / 2) * (n : ℝ)) ^ 2 := by
          rw [hB2]
          field_simp [hNne]
  refine ⟨ω, hω0, hL2, ?_⟩
  have hsqrt_le : Real.sqrt (∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2)
      ≤ (n : ℝ) ^ (4 / 3 + η / 2) := by
    refine le_trans (Real.sqrt_le_sqrt hdsq) (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hnpos)]
    congr 1
    ring
  have hprod : Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η))
      * Real.sqrt (∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2)
      ≤ (e / 2) * (n : ℝ) := by
    have hsq : (Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η))
        * Real.sqrt (∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2)) ^ 2
        ≤ (((e / 2) * (n : ℝ))) ^ 2 := by
      rw [mul_pow, hB2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      calc ((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η)
            * (∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η) * (n : ℝ) ^ (8 / 3 + η) :=
              mul_le_mul_of_nonneg_left hdsq (div_nonneg (sq_nonneg _) (le_of_lt hNpos))
        _ = ((e / 2) * (n : ℝ)) ^ 2 := by field_simp [hNne]
    have hx : 0 ≤ Real.sqrt (((e / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ^ (8 / 3 + η))
        * Real.sqrt (∑ m ∈ Finset.Icc n (2 * n), (max 0 (-(deepCoeff n m).re)) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hy : 0 ≤ (e / 2) * (n : ℝ) := mul_nonneg (by linarith) (le_of_lt hnpos)
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hx, abs_of_nonneg hy] at this
  rw [hωval]
  linarith [hprod]

/-! ## Assembly: the frozen statement follows from the moment bound + the transfer input -/

/-- The single remaining analytic input: the Fejér/window transfer from the
weighted mean of the deep coefficients to the `n`-th one. -/
def TransferInput (e η : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ ω : ℕ → ℝ, (∀ m, 0 ≤ ω m) →
    (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
      ≤ ((e / 2) * (n : ℝ)) ^ 2 →
    (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
      ≤ (deepMinor n).re

/-- The frozen platform statement, conditional on the (proved) unconditional
second moment and on `TransferInput`. -/
theorem antispike_of_transfer
    (hmom : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η))
    (htransfer : ∀ e η : ℝ, 0 < e → 0 < η → TransferInput e η) :
    ∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re := by
  intro e he
  obtain ⟨Nm, hmomN⟩ := hmom 1 (by norm_num)
  obtain ⟨Nt, htr⟩ := htransfer e 1 he (by norm_num)
  refine ⟨1, max (max Nm Nt) 1, by norm_num, ?_⟩
  intro n hn hne
  have hn1 : 1 ≤ n := le_trans (le_max_right (max Nm Nt) 1) hn
  have hNm : Nm ≤ n := le_trans (le_trans (le_max_left Nm Nt) (le_max_left (max Nm Nt) 1)) hn
  have hNt : Nt ≤ n := le_trans (le_trans (le_max_right Nm Nt) (le_max_left (max Nm Nt) 1)) hn
  obtain ⟨ω, hω0, hωL2, _hωval⟩ :=
    exists_weights_of_moment n e 1 he (by norm_num) hn1 (hmomN n hNm)
  exact ⟨ω, hω0, hωL2, htr n hNt hne ω hω0 hωL2⟩

/-- The frozen statement follows from a single one-sided bound on `deepMinor`
(no linear negative spike): the weights `ω ≡ 0` are always admissible. -/
theorem frozen_of_deepMinor_bound
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -((e / 2) * (n : ℝ)) ≤ (deepMinor n).re) :
    ∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨1, N, by norm_num, ?_⟩
  intro n hn hne
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · simpa using (sq_nonneg ((e / 2) * (n : ℝ)))
  · simpa using hN n hn hne

/-- The converse direction: the frozen statement (plus the unconditional second
moment) forces `deepMinor` to have no linear negative spike.  So the frozen task
is *equivalent* to that single one-sided bound. -/
theorem deepMinor_bound_of_frozen_moment
    (hmom : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η))
    (hfrozen : ∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (deepMinor n).re := by
  intro e he
  obtain ⟨ηf, Nf, hηf, hfroz⟩ := hfrozen e he
  obtain ⟨Nm, hmomN⟩ := hmom ηf hηf
  refine ⟨max (max Nf Nm) 2, ?_⟩
  intro n hn hne
  have hnf : Nf ≤ n := le_trans (le_trans (le_max_left Nf Nm) (le_max_left (max Nf Nm) 2)) hn
  have hnm : Nm ≤ n := le_trans (le_trans (le_max_right Nf Nm) (le_max_left (max Nf Nm) 2)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right (max Nf Nm) 2) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨ω, hω0, hbud, htr⟩ := hfroz n hnf hne
  have hRe2 : ∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2 ≤ (n : ℝ) ^ (8 / 3 + ηf) := by
    refine le_trans (Finset.sum_le_sum ?_) (hmomN n hnm)
    intro m _
    have h1 := Complex.sq_norm (deepCoeff n m)
    have h2 := Complex.normSq_apply (deepCoeff n m)
    calc (deepCoeff n m).re ^ 2 ≤ (deepCoeff n m).re ^ 2 + (deepCoeff n m).im ^ 2 := by
          nlinarith [sq_nonneg (deepCoeff n m).im]
      _ = ‖deepCoeff n m‖ ^ 2 := by rw [h1, h2]; ring
  have hnn : 0 ≤ (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
      * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq : (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) ^ 2
      ≤ (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
        * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hprod : (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
      * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2) ≤ ((e / 2) * (n : ℝ)) ^ 2 := by
    have hNpos : 0 < (n : ℝ) ^ (8 / 3 + ηf) := Real.rpow_pos_of_pos hnpos _
    calc (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
          * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2)
        ≤ (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + ηf) :=
            mul_le_mul_of_nonneg_left hRe2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((e / 2) * (n : ℝ)) ^ 2 := hbud
  have hsqrt : Real.sqrt ((∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
      * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2)) ≤ (e / 2) * (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_sq (mul_nonneg (by linarith) (le_of_lt hnpos))] at h
  have hlow : -((e / 2) * (n : ℝ)) ≤ ∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re := by
    have habs : |∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re|
        ≤ Real.sqrt ((∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
          * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2)) := by
      rw [show |∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re|
          = Real.sqrt ((∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) ^ 2)
          from (Real.sqrt_sq_eq_abs _).symm]
      exact Real.sqrt_le_sqrt hsq
    have h1 : -(Real.sqrt ((∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2)
        * (∑ m ∈ Finset.Icc n (2 * n), (deepCoeff n m).re ^ 2)))
        ≤ ∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re := (abs_le.mp habs).1
    linarith
  linarith

end

/-- Under the platform's unconditional second-moment theorem the frozen
antispike statement is *equivalent* to the plain one-sided bound on
`deepMinor`.  So the task is exactly that analytic bound: there is no weaker
"component" one could prove separately. -/
theorem antispike_equiv_of_moment
    (hmom : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ m ∈ Finset.Icc n (2 * n), ‖deepCoeff n m‖ ^ 2 ≤ (n : ℝ) ^ (8 / 3 + η)) :
    (∀ e : ℝ, 0 < e → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ n : ℕ, N ≤ n → Even n →
      ∃ ω : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ω m) ∧
        (∑ m ∈ Finset.Icc n (2 * n), (ω m) ^ 2) * (n : ℝ) ^ (8 / 3 + η)
          ≤ ((e / 2) * (n : ℝ)) ^ 2 ∧
        (∑ m ∈ Finset.Icc n (2 * n), ω m * (deepCoeff n m).re) - (e / 2) * (n : ℝ)
          ≤ (deepMinor n).re)
    ↔ (∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(e * (n : ℝ)) ≤ (deepMinor n).re) := by
  constructor
  · exact deepMinor_bound_of_frozen_moment hmom
  · intro hb
    apply frozen_of_deepMinor_bound
    intro e he
    obtain ⟨N, hN⟩ := hb (e / 2) (by linarith)
    exact ⟨N, fun n hn hne => hN n hn hne⟩


end AntispikeShiftTransfer