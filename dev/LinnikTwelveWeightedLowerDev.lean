import Mathlib

/-!
# Dev skeleton for `L-goldbach-linnik-twelve-weighted-lower-grh`

Incremental formalization of the GRH-conditional twelve-power weighted lower bound.
The frozen statement lives in `LinnikTwelveWeightedLowerGrh` (bottom of this file, still
a skeleton).  The lemmas above it are genuine, reusable facts about the weight and
Mangoldt factors used by the weighted sieve (`w`, `th`, `wf`, `L`, `Le`, `cnt`, `c`).

TODO (in order):
1. `wf` (Fejer-3 weights) product-sum factorisation over `Fin j -> Fin L`.
2. `L`/`Le` growth: for `N > (2^13-2)*2^61 + 4*10^18`, `L = Nat.log 2 (101N/800)` is large.
3. Major-arc main term: `W >= (1 - errors) * 2 * E2` with `E2 = 3N/8` (needs the paper's
   `C_{E2} <= 19.8665`, Weil-Cosine minor-arc bound, Selberg sieve, Fejer-3 automaton).
4. Compare with `U` from `LinnikTwelveUnsplitUpper` and conclude `U < W`.
-/

noncomputable section

namespace Conjectures.Goldbach.LinnikTwelveWeightedDev

/-- `w n = sin(pi n / N)^2`, the Selberg weight. -/
def wSq (N n : ℕ) : ℝ := Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2

/-- `th n = log n` on primes, `0` elsewhere. -/
def th (n : ℕ) : ℝ := if Nat.Prime n then Real.log (n : ℝ) else 0

/-- `cnt M = sum_{n < M} th n * th (M-n) * w n * w (M-n)`. -/
def cnt (N M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * wSq N n * wSq N (M - n)

/-- Fejer-3 band weight used by the weighted sieve. -/
def wf (L m : ℕ) : ℝ :=
  if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1

/-- Sieve coefficients `c r = C(d,r) (-1/5)^r / (4/5)^d`. -/
def csieve (d r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d

lemma wSq_nonneg (N n : ℕ) : 0 ≤ wSq N n := by
  unfold wSq; positivity

lemma wSq_le_one (N n : ℕ) : wSq N n ≤ 1 := by
  unfold wSq
  simpa using Real.sin_sq_le_one (Real.pi * (n : ℝ) / (N : ℝ))

lemma wSq_symm {N n : ℕ} (hN : 0 < N) (hn : n ≤ N) : wSq N (N - n) = wSq N n := by
  have hcast : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hn]
  have harg : Real.pi * ((N - n : ℕ) : ℝ) / (N : ℝ) = Real.pi - Real.pi * (n : ℝ) / (N : ℝ) := by
    rw [hcast]; field_simp
  unfold wSq
  rw [harg, Real.sin_pi_sub]

lemma th_nonneg (n : ℕ) : 0 ≤ th n := by
  unfold th
  split_ifs with h
  · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le
    exact Real.log_nonneg (by linarith)
  · exact le_refl 0

lemma th_le_log {n N : ℕ} (hN : 2 ≤ N) (hn : n ≤ N) : th n ≤ Real.log (N : ℝ) := by
  unfold th
  split_ifs with h
  · have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.two_le
    exact Real.log_le_log (by linarith) (by exact_mod_cast hn)
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    simpa using this

lemma cnt_nonneg (N M : ℕ) : 0 ≤ cnt N M := by
  unfold cnt
  refine Finset.sum_nonneg (fun n _ => ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (th_nonneg n) (th_nonneg (M - n))) (wSq_nonneg N n)) (wSq_nonneg N (M - n))

lemma wf_nonneg (L m : ℕ) : 0 ≤ wf L m := by
  unfold wf
  split_ifs <;> norm_num

lemma wf_le_one (L m : ℕ) : wf L m ≤ 1 := by
  unfold wf
  split_ifs <;> norm_num

/-- The sieve coefficients sum to one (binomial theorem). -/
lemma sum_csieve (d : ℕ) : ∑ r ∈ Finset.range (d + 1), csieve d r = 1 := by
  unfold csieve
  have hden : ((4 : ℝ) / 5) ^ d ≠ 0 := by positivity
  rw [← Finset.sum_div]
  have hbin : ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r
      = ((4 : ℝ) / 5) ^ d := by
    have h2 := add_pow (-1 / 5 : ℝ) 1 d
    rw [add_comm (-1 / 5 : ℝ) 1] at h2
    rw [show (1 : ℝ) + (-1 / 5) = (4 : ℝ) / 5 by norm_num] at h2
    rw [h2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [one_pow, mul_one]
    ring
  rw [hbin]
  exact div_self hden

/-- Absolute sieve coefficients sum to `(3/2)^d`, the major-arc error factor. -/
lemma sum_abs_csieve (d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), |csieve d r| = ((3 : ℝ) / 2) ^ d := by
  have hterm : ∀ r ∈ Finset.range (d + 1),
      |csieve d r| = (Nat.choose d r : ℝ) * (1 / 5 : ℝ) ^ r / ((4 : ℝ) / 5) ^ d := by
    intro r _
    unfold csieve
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 / 5 : ℝ) ^ d)]
    have h15 : |(-1 / 5 : ℝ)| = (1 / 5 : ℝ) := by norm_num
    have hnum : |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r|
        = (Nat.choose d r : ℝ) * (1 / 5 : ℝ) ^ r := by
      rw [abs_mul, abs_pow, h15, abs_of_nonneg (Nat.cast_nonneg (d.choose r))]
    rw [hnum]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hden : ((4 : ℝ) / 5) ^ d ≠ 0 := by positivity
  have hbin : ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ) * (1 / 5 : ℝ) ^ r
      = ((6 : ℝ) / 5) ^ d := by
    have h2 := add_pow (1 / 5 : ℝ) 1 d
    rw [add_comm (1 / 5 : ℝ) 1] at h2
    rw [show (1 : ℝ) + (1 / 5) = (6 : ℝ) / 5 by norm_num] at h2
    rw [h2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [one_pow, mul_one]
    ring
  rw [hbin]
  rw [← div_pow ((6 : ℝ) / 5) ((4 : ℝ) / 5) d]
  norm_num


/-- Reindexing a sum over `Fin L` with `+1` to `Ico 1 (L+1)`. -/
lemma sum_fin_succ_eq_Ico (L : ℕ) (g : ℕ → ℝ) :
    (∑ a : Fin L, g ((a : ℕ) + 1)) = ∑ m ∈ Finset.Ico 1 (L + 1), g m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1))]
  rw [Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- The Fejer-3 weights factor over `Fin j -> Fin L` (multiplicativity of the main term). -/
lemma sum_prod_wf (L j : ℕ) :
    (∑ a : Fin L, wf L ((a : ℕ) + 1)) ^ j
      = ∑ m : Fin j → Fin L, ∏ i, wf L ((m i : ℕ) + 1) := by
  rw [Finset.sum_pow']
  simp

/-- Number of restricted digit tuples whose binary weight is `< 12`. -/
def bad (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card

lemma bad_zero : bad 0 = 1 := by
  simp [bad]

lemma bad_le_pow (j : ℕ) : bad j ≤ 4 ^ j := by
  unfold bad
  calc ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card
      ≤ (Finset.univ : Finset (Fin j → Fin 4)).card := Finset.card_filter_le _ _
    _ = 4 ^ j := by simp

/-- With at least twelve coordinates, every tuple already has binary weight `≥ 12`. -/
lemma bad_eq_zero_of_twelve_le (j : ℕ) (hj : 12 ≤ j) : bad j = 0 := by
  unfold bad
  have hempty : (Finset.univ : Finset (Fin j → Fin 4)).filter
      (fun f => ∑ i, 2 ^ (f i : ℕ) < 12) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro f _ hf
    have h1 : ∀ i : Fin j, 1 ≤ 2 ^ (f i : ℕ) := fun i => by
      have hpos : 0 < 2 ^ (f i : ℕ) := pow_pos (by norm_num : (0 : ℕ) < 2) _
      omega
    have hsum : j ≤ ∑ i : Fin j, 2 ^ (f i : ℕ) := by
      calc j = ∑ i : Fin j, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin j, 2 ^ (f i : ℕ) := Finset.sum_le_sum (fun i _ => h1 i)
    omega
  rw [hempty]
  simp

/-- For `j ≥ 11` at most the all-zero tuple has binary weight `< 12`. -/
lemma bad_le_one_of_eleven_le (j : ℕ) (hj : 11 ≤ j) : bad j ≤ 1 := by
  unfold bad
  have hzero : ∀ f ∈ (Finset.univ : Finset (Fin j → Fin 4)).filter
      (fun f => ∑ i, 2 ^ (f i : ℕ) < 12), f = fun _ => 0 := by
    intro f hf
    funext i
    by_contra hne
    have hval : (f i : ℕ) < 4 := (f i).isLt
    have hi : 1 ≤ (f i : ℕ) := by omega
    have h2 : 2 ≤ 2 ^ (f i : ℕ) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f i : ℕ) := Nat.pow_le_pow_right (by norm_num) hi
    have hlt : ∑ k : Fin j, 2 ^ (f k : ℕ) < 12 := (Finset.mem_filter.mp hf).2
    have hge1 : ∀ k ∈ (Finset.univ.erase i : Finset (Fin j)), 1 ≤ 2 ^ (f k : ℕ) := by
      intro k _
      have hpos : 0 < 2 ^ (f k : ℕ) := pow_pos (by norm_num : (0 : ℕ) < 2) _
      omega
    have hrest : (j - 1) ≤ ∑ k ∈ (Finset.univ.erase i : Finset (Fin j)), 2 ^ (f k : ℕ) := by
      calc j - 1 = ((Finset.univ.erase i : Finset (Fin j))).card := by simp
        _ = ∑ k ∈ (Finset.univ.erase i : Finset (Fin j)), (1 : ℕ) := by simp
        _ ≤ ∑ k ∈ (Finset.univ.erase i : Finset (Fin j)), 2 ^ (f k : ℕ) :=
            Finset.sum_le_sum hge1
    have hsplit : ∑ k : Fin j, 2 ^ (f k : ℕ)
        = 2 ^ (f i : ℕ) + ∑ k ∈ (Finset.univ.erase i : Finset (Fin j)), 2 ^ (f k : ℕ) := by
      rw [eq_comm]
      exact Finset.add_sum_erase (Finset.univ : Finset (Fin j)) (fun k => 2 ^ (f k : ℕ)) (Finset.mem_univ i)
    omega
  have hsub : (Finset.univ : Finset (Fin j → Fin 4)).filter
      (fun f => ∑ i, 2 ^ (f i : ℕ) < 12) ⊆ {fun _ => (0 : Fin 4)} := by
    intro f hf
    rw [Finset.mem_singleton]
    exact hzero f hf
  calc ((Finset.univ : Finset (Fin j → Fin 4)).filter
      (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card
      ≤ ({fun _ => (0 : Fin 4)} : Finset (Fin j → Fin 4)).card := Finset.card_le_card hsub
    _ = 1 := by simp

/-- Exactly one tuple (`0`) survives at `j = 11`. -/
lemma bad_eq_one_eleven : bad 11 = 1 := by
  have hle : bad 11 ≤ 1 := bad_le_one_of_eleven_le 11 (le_refl 11)
  have hmem : (fun _ => (0 : Fin 4)) ∈ (Finset.univ : Finset (Fin 11 → Fin 4)).filter
      (fun f => ∑ i, 2 ^ (f i : ℕ) < 12) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp
  have hge : 1 ≤ bad 11 := by
    unfold bad
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  omega


/-- Key counting inequality: with `j ≥ 10` coordinates the number of digit tuples of
binary weight `< 12` is at most `1 + j` (the all-zero tuple and the `j` unit vectors). -/
lemma bad_le_succ_of_ten_le (j : ℕ) (hj : 10 ≤ j) : bad j ≤ 1 + j := by
  unfold bad
  have hterm : ∀ (f : Fin j → Fin 4) (i : Fin j),
      1 + (if f i ≠ 0 then 1 else 0) ≤ 2 ^ (f i : ℕ) := by
    intro f i
    by_cases h : f i = 0
    · simp [h]
    · have hval : (f i : ℕ) < 4 := (f i).isLt
      have h1 : 1 ≤ (f i : ℕ) := by omega
      have h2 : 2 ≤ 2 ^ (f i : ℕ) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (f i : ℕ) := Nat.pow_le_pow_right (by norm_num) h1
      simp [show f i ≠ 0 from h]
      omega
  have hcard : ∀ f : Fin j → Fin 4, (∑ i, 2 ^ (f i : ℕ) < 12) →
      (Finset.univ.filter (fun i : Fin j => f i ≠ 0)).card ≤ 1 := by
    intro f hlt
    have hsum : ∑ i : Fin j, (1 + (if f i ≠ 0 then 1 else 0)) ≤ ∑ i : Fin j, 2 ^ (f i : ℕ) :=
      Finset.sum_le_sum (fun i _ => hterm f i)
    have hleft : ∑ i : Fin j, (1 + (if f i ≠ 0 then 1 else 0))
        = j + (Finset.univ.filter (fun i : Fin j => f i ≠ 0)).card := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin j, (1 : ℕ) = j := by simp
      have h2 : ∑ i : Fin j, (if f i ≠ 0 then (1 : ℕ) else 0)
          = (Finset.univ.filter (fun i : Fin j => f i ≠ 0)).card := by
        rw [Finset.card_filter]
      rw [h1, h2]
    omega
  have hsub : (Finset.univ.filter (fun f : Fin j → Fin 4 => ∑ i, 2 ^ (f i : ℕ) < 12)) ⊆
      ({fun _ => (0 : Fin 4)} : Finset (Fin j → Fin 4)) ∪
        (Finset.univ.image (fun i : Fin j => Function.update (fun _ => (0 : Fin 4)) i (1 : Fin 4))) := by
    intro f hf
    have hlt : ∑ i, 2 ^ (f i : ℕ) < 12 := (Finset.mem_filter.mp hf).2
    have hc := hcard f hlt
    rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun i : Fin j => f i ≠ 0)).card with h0 | hpos
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_singleton]
      funext k
      have hnot : k ∉ (Finset.univ.filter (fun i : Fin j => f i ≠ 0)) := by
        rw [Finset.card_eq_zero.mp h0]
        simp
      simpa using hnot
    · rw [Finset.mem_union]
      right
      have hone : (Finset.univ.filter (fun i : Fin j => f i ≠ 0)).card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      have hk : ∀ k, k ≠ i → f k = 0 := by
        intro k hkne
        have hnot : k ∉ (Finset.univ.filter (fun i : Fin j => f i ≠ 0)) := by
          rw [hi]
          simp [hkne]
        simpa using hnot
      have hfi : f i ≠ 0 := by
        have hmem : i ∈ (Finset.univ.filter (fun i : Fin j => f i ≠ 0)) := by
          rw [hi]
          simp
        simpa using hmem
      have hsum_rest : ∑ k ∈ (Finset.univ.erase i), 2 ^ (f k : ℕ) = j - 1 := by
        have hc' : ∑ k ∈ (Finset.univ.erase i), 2 ^ (f k : ℕ)
            = ∑ k ∈ (Finset.univ.erase i), (1 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro k hk'
          have hkne : k ≠ i := Finset.ne_of_mem_erase hk'
          simp [hk k hkne]
        rw [hc']
        simp
      have hsplit : ∑ k : Fin j, 2 ^ (f k : ℕ)
          = 2 ^ (f i : ℕ) + ∑ k ∈ (Finset.univ.erase i), 2 ^ (f k : ℕ) := by
        rw [eq_comm]
        exact Finset.add_sum_erase (Finset.univ : Finset (Fin j)) (fun k => 2 ^ (f k : ℕ)) (Finset.mem_univ i)
      have hpow_lt : 2 ^ (f i : ℕ) < 3 := by omega
      have hfi_one : (f i : ℕ) = 1 := by
        have hval : (f i : ℕ) < 4 := (f i).isLt
        have hne : (f i : ℕ) ≠ 0 := by simpa using hfi
        have hle2 : 2 ^ (f i : ℕ) ≤ 2 := by omega
        have hle1 : (f i : ℕ) ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ (f i : ℕ) := by omega
          have h4 : 4 ≤ 2 ^ (f i : ℕ) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (f i : ℕ) := Nat.pow_le_pow_right (by norm_num) h2
          omega
        omega
      rw [Finset.mem_image]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      funext k
      by_cases hk' : k = i
      · subst hk'
        apply Fin.ext
        simp [Function.update, hfi_one]
      · have h0 : f k = 0 := hk k hk'
        simp [Function.update, hk', h0]
  calc ((Finset.univ.filter (fun f : Fin j → Fin 4 => ∑ i, 2 ^ (f i : ℕ) < 12)).card)
      ≤ (({fun _ => (0 : Fin 4)} : Finset (Fin j → Fin 4)) ∪
          (Finset.univ.image (fun i : Fin j => Function.update (fun _ => (0 : Fin 4)) i (1 : Fin 4)))).card :=
        Finset.card_le_card hsub
    _ ≤ ({fun _ => (0 : Fin 4)} : Finset (Fin j → Fin 4)).card +
          (Finset.univ.image (fun i : Fin j => Function.update (fun _ => (0 : Fin 4)) i (1 : Fin 4))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + j := by
        have hle : (Finset.univ.image (fun i : Fin j => Function.update (fun _ => (0 : Fin 4)) i (1 : Fin 4))).card ≤ j := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin j)))
            (f := fun i : Fin j => Function.update (fun _ => (0 : Fin 4)) i (1 : Fin 4))
        rw [Finset.card_singleton]
        omega


/-- Piecewise cell bound: `j + 1` in the top cells, `4 ^ j` below. -/
lemma bad_le_cell (j : ℕ) : bad j ≤ if 10 ≤ j then j + 1 else 4 ^ j := by
  by_cases h : 10 ≤ j
  · have h1 := bad_le_succ_of_ten_le j h
    have h2 : bad j ≤ j + 1 := by omega
    simpa [h] using h2
  · simpa [h] using bad_le_pow j

/-- For the huge `N` of the gap, `L = Nat.log 2 (101*N/800)` is at least `3`. -/
lemma L_ge_three (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    3 ≤ Nat.log 2 (101 * N / 800) := by
  have h6400 : 6400 ≤ 101 * N := by omega
  have h : 2 ^ 3 ≤ 101 * N / 800 := by omega
  exact Nat.le_log_of_pow_le (by norm_num) h

/-- `Le = L - 2` is positive once `L ≥ 3`. -/
lemma Le_pos {L : ℕ} (hL : 3 ≤ L) : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := by
  have h : 0 < L - 2 := by omega
  exact_mod_cast h


/-- Weighted count of Goldbach pairs is at most `N log^2 N` (the same bound `LinnikTwelveUnsplitUpper` uses). -/
lemma cnt_le (N M : ℕ) (hN : 2 ≤ N) (hM : M ≤ N) :
    cnt N M ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hLR : 0 ≤ Real.log (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.log_nonneg h1
  have hstep : ∀ n ∈ Finset.Ico 1 M,
      th n * th (M - n) * wSq N n * wSq N (M - n) ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnM : n < M := (Finset.mem_Ico.mp hn).2
    have hnN : n ≤ N := by omega
    have hMn : M - n ≤ N := by omega
    have h1 : th n ≤ Real.log (N : ℝ) := th_le_log hN hnN
    have h2 : th (M - n) ≤ Real.log (N : ℝ) := th_le_log hN hMn
    have hp2 : 0 ≤ th (M - n) := th_nonneg (M - n)
    have hp3 : 0 ≤ wSq N n := wSq_nonneg N n
    have hp4 : 0 ≤ wSq N (M - n) := wSq_nonneg N (M - n)
    have h3 : wSq N n ≤ 1 := wSq_le_one N n
    have h4 : wSq N (M - n) ≤ 1 := wSq_le_one N (M - n)
    calc th n * th (M - n) * wSq N n * wSq N (M - n)
        = (th n * th (M - n)) * (wSq N n * wSq N (M - n)) := by ring
      _ ≤ (Real.log (N : ℝ) * Real.log (N : ℝ)) * (1 * 1) :=
          mul_le_mul (mul_le_mul h1 h2 hp2 hLR) (mul_le_mul h3 h4 hp4 zero_le_one) (by positivity) (by positivity)
      _ = (Real.log (N : ℝ)) ^ 2 := by ring
  calc cnt N M
      = ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * wSq N n * wSq N (M - n) := rfl
    _ ≤ ∑ _n ∈ Finset.Ico 1 M, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hstep
    _ = ((Finset.Ico 1 M).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hcard : (Finset.Ico 1 M).card ≤ N := by
          rw [Nat.card_Ico]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)


lemma wf_one (L : ℕ) : wf L 1 = 1 / 3 := by
  unfold wf; simp

lemma wf_two (L : ℕ) (hL : 5 ≤ L) : wf L 2 = 2 / 3 := by
  unfold wf
  have h1 : ¬ ((2 : ℕ) = 1 ∨ 2 = L) := by omega
  have h2 : ((2 : ℕ) = 2 ∨ 2 + 1 = L) := Or.inl rfl
  rw [if_neg h1, if_pos h2]

lemma wf_pen (L : ℕ) (hL : 5 ≤ L) : wf L (L - 1) = 2 / 3 := by
  unfold wf
  have h1 : ¬ ((L - 1 : ℕ) = 1 ∨ L - 1 = L) := by omega
  have h2 : ((L - 1 : ℕ) = 2 ∨ (L - 1) + 1 = L) := Or.inr (by omega)
  rw [if_neg h1, if_pos h2]

lemma wf_top (L : ℕ) (hL : 5 ≤ L) : wf L L = 1 / 3 := by
  unfold wf
  have h1 : ((L : ℕ) = 1 ∨ L = L) := Or.inr rfl
  rw [if_pos h1]

lemma wf_middle (L m : ℕ) (hL : 5 ≤ L) (hm3 : 3 ≤ m) (hmL : m < L - 1) : wf L m = 1 := by
  unfold wf
  have h1 : ¬ (m = 1 ∨ m = L) := by omega
  have h2 : ¬ (m = 2 ∨ m + 1 = L) := by omega
  rw [if_neg h1, if_neg h2]

/-- Fejer-3 weights sum to `L - 2`, i.e. to `Le`: the normalisation behind `W`. -/
lemma sum_wf (L : ℕ) (hL : 5 ≤ L) :
    ∑ m ∈ Finset.Ico 1 (L + 1), wf L m = ((L - 2 : ℕ) : ℝ) := by
  have hset : Finset.Ico 1 (L + 1)
      = insert 1 (insert 2 (insert (L - 1) (insert L (Finset.Ico 3 (L - 1))))) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hs1 : (1 : ℕ) ∉ insert 2 (insert (L - 1) (insert L (Finset.Ico 3 (L - 1)))) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hs2 : (2 : ℕ) ∉ insert (L - 1) (insert L (Finset.Ico 3 (L - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hs3 : (L - 1 : ℕ) ∉ insert L (Finset.Ico 3 (L - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hs4 : (L : ℕ) ∉ Finset.Ico 3 (L - 1) := by
    simp only [Finset.mem_Ico]; omega
  rw [hset, Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_insert hs3, Finset.sum_insert hs4]
  rw [wf_one, wf_two L hL, wf_pen L hL, wf_top L hL]
  have hmiddle : ∑ m ∈ Finset.Ico 3 (L - 1), wf L m = ((L - 4 : ℕ) : ℝ) := by
    have hc : ∀ m ∈ Finset.Ico 3 (L - 1), wf L m = (1 : ℝ) := by
      intro m hm
      exact wf_middle L m hL (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [show L - 1 - 3 = L - 4 by omega]
  rw [hmiddle]
  have hcast : ((L - 4 : ℕ) : ℝ) = (L : ℝ) - 4 := by
    push_cast [show (4 : ℕ) ≤ L by omega]; ring
  have hcast2 : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    push_cast [show (2 : ℕ) ≤ L by omega]; ring
  rw [hcast2, hcast]
  ring


/-- Normalised Fejer-3 weights are a probability distribution on `Fin j -> Fin L`. -/
lemma sum_prod_wf_div (L j : ℕ) (hL : 5 ≤ L) :
    ∑ m : Fin j → Fin L, ∏ i, (wf L ((m i : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) = 1 := by
  have hLe : ((L - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Le_pos (by omega))
  have hprod : ∀ m : Fin j → Fin L,
      ∏ i, (wf L ((m i : ℕ) + 1) / ((L - 2 : ℕ) : ℝ))
        = (∏ i, wf L ((m i : ℕ) + 1)) / ((L - 2 : ℕ) : ℝ) ^ j := by
    intro m
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hprod]
  rw [← Finset.sum_div]
  rw [← sum_prod_wf L j, sum_fin_succ_eq_Ico L (wf L), sum_wf L hL]
  exact div_self (pow_ne_zero j hLe)


/-- `L = Nat.log 2 (101 * N / 800)`, the statement's band count. -/
def Lfn (N : ℕ) : ℕ := Nat.log 2 (101 * N / 800)

/-- `Le = L - 2`, the statement's normalisation. -/
def Lefn (N : ℕ) : ℝ := ((Lfn N - 2 : ℕ) : ℝ)

/-- Normalised Fejer-3 weight of one restricted digit tuple. -/
def tupleWeight (N j : ℕ) (m : Fin j → Fin (Lfn N)) : ℝ :=
  ∏ i, wf (Lfn N) ((m i : ℕ) + 1) / Lefn N

/-- Inner (`r`-th) summand of `W`. -/
def innerSum (N d r : ℕ) : ℝ :=
  ∑ m : Fin (12 - r) → Fin (Lfn N),
    tupleWeight N (12 - r) m *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N
        then cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)

/-- Weighted main term `W`. -/
def Wfn (N d : ℕ) : ℝ := ∑ r ∈ Finset.range (d + 1), csieve d r * innerSum N d r

lemma Lfn_ge_three (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    3 ≤ Lfn N := by
  have h6400 : 6400 ≤ 101 * N := by omega
  have h : 2 ^ 3 ≤ 101 * N / 800 := by omega
  simpa [Lfn] using Nat.le_log_of_pow_le (by norm_num) h


lemma Lfn_ge_56 (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    56 ≤ Lfn N := by
  have h : 2 ^ 56 ≤ 101 * N / 800 := by omega
  simpa [Lfn] using Nat.le_log_of_pow_le (by norm_num) h

lemma pow_two_le_div_mul_pow (N : ℕ) (j : ℕ) (hj : 1 ≤ j) (h4 : 4 ≤ Lefn N) :
    (4 : ℝ) ^ j ≤ (4 / Lefn N) * (Lefn N) ^ j := by
  have hLe0 : (0 : ℝ) < Lefn N := lt_of_lt_of_le (by norm_num) h4
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk2 : (4 : ℝ) ^ k ≤ (Lefn N) ^ k := pow_le_pow_left₀ (by norm_num) h4 k
  calc (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
    _ ≤ 4 * (Lefn N) ^ k := by nlinarith [hk2]
    _ = (4 / Lefn N) * (Lefn N) ^ (k + 1) := by
        rw [pow_succ]
        field_simp

lemma Lfn_ge_five (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    5 ≤ Lfn N := by
  have h25600 : 25600 ≤ 101 * N := by omega
  have h : 2 ^ 5 ≤ 101 * N / 800 := by omega
  simpa [Lfn] using Nat.le_log_of_pow_le (by norm_num) h

lemma Lefn_pos (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) : 0 < Lefn N := by
  simpa [Lefn] using Le_pos (Lfn_ge_three N hN)

lemma tupleWeight_nonneg (N j : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (m : Fin j → Fin (Lfn N)) : 0 ≤ tupleWeight N j m := by
  unfold tupleWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  exact div_nonneg (wf_nonneg _ _) (le_of_lt (Lefn_pos N hN))

lemma sum_tupleWeight (N j : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    ∑ m : Fin j → Fin (Lfn N), tupleWeight N j m = 1 := by
  have h5 : 5 ≤ Lfn N := Lfn_ge_five N hN
  have h := sum_prod_wf_div (Lfn N) j h5
  simpa [tupleWeight, Lefn] using h

lemma innerSum_nonneg (N d r : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    0 ≤ innerSum N d r := by
  unfold innerSum
  refine Finset.sum_nonneg (fun m _ => ?_)
  refine mul_nonneg (tupleWeight_nonneg N (12 - r) hN m) ?_
  split_ifs with h
  · exact cnt_nonneg N (N - ∑ i, 2 ^ ((m i : ℕ) + 1))
  · exact le_refl 0

lemma innerSum_le (N d r : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    innerSum N d r ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hbase : ∀ m : Fin (12 - r) → Fin (Lfn N),
      tupleWeight N (12 - r) m *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N
            then cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
        ≤ tupleWeight N (12 - r) m * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    intro m
    have htw : 0 ≤ tupleWeight N (12 - r) m := tupleWeight_nonneg N (12 - r) hN m
    refine mul_le_mul_of_nonneg_left ?_ htw
    split_ifs with h
    · exact cnt_le N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) hN2 (Nat.sub_le _ _)
    · exact mul_nonneg (by positivity) (sq_nonneg _)
  calc innerSum N d r
      = ∑ m : Fin (12 - r) → Fin (Lfn N),
          tupleWeight N (12 - r) m *
            (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N
              then cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) := rfl
    _ ≤ ∑ m : Fin (12 - r) → Fin (Lfn N),
          tupleWeight N (12 - r) m * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum (fun m _ => hbase m)
    _ = (∑ m : Fin (12 - r) → Fin (Lfn N), tupleWeight N (12 - r) m) *
          ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by rw [Finset.sum_mul]
    _ = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by rw [sum_tupleWeight N (12 - r) hN]; ring

lemma innerSum_abs_le (N d r : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    |innerSum N d r| ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  rw [abs_of_nonneg (innerSum_nonneg N d r hN)]
  exact innerSum_le N d r hN

lemma Wfn_abs_le (N d : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    |Wfn N d| ≤ ((3 : ℝ) / 2) ^ d * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  have hterm : ∀ r ∈ Finset.range (d + 1),
      |csieve d r * innerSum N d r| ≤ |csieve d r| * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    intro r _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (innerSum_abs_le N d r hN) (abs_nonneg _)
  calc |Wfn N d|
      = |∑ r ∈ Finset.range (d + 1), csieve d r * innerSum N d r| := rfl
    _ ≤ ∑ r ∈ Finset.range (d + 1), |csieve d r * innerSum N d r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (d + 1), |csieve d r| * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (d + 1), |csieve d r|) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [Finset.sum_mul]
    _ = ((3 : ℝ) / 2) ^ d * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [sum_abs_csieve d]


/-- The statement's `U` (error term) with explicit definitions. -/
def Ufn (N d : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 d,
    |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / (Lefn N) ^ (12 - r)

/-- Bridge: the frozen statement's `let`-chain is definitionally the explicit `Ufn`/`Wfn` form. -/
example (N d : ℕ) : (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) ↔ Ufn N d < Wfn N d := Iff.rfl

lemma wSq_zero (N : ℕ) : wSq N 0 = 0 := by
  simp [wSq]

lemma wSq_self {N : ℕ} (hN : N ≠ 0) : wSq N N = 0 := by
  unfold wSq
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have harg : Real.pi * (N : ℝ) / (N : ℝ) = Real.pi := by field_simp
  rw [harg, Real.sin_pi]
  ring

lemma wSq_half {N : ℕ} (hN : 2 ∣ N) (hN0 : N ≠ 0) : wSq N (N / 2) = 1 := by
  unfold wSq
  have hcast : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    rw [Nat.cast_div hN (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
    norm_num
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  have harg : Real.pi * ((N / 2 : ℕ) : ℝ) / (N : ℝ) = Real.pi / 2 := by
    rw [hcast]; field_simp
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- `sin x >= 1/2` on `[pi/6, 5 pi/6]`. -/
lemma sin_ge_half_band (x : ℝ) (h1 : Real.pi / 6 ≤ x) (h2 : x ≤ 5 * Real.pi / 6) :
    (1 / 2 : ℝ) ≤ Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  by_cases hx : x ≤ Real.pi / 2
  · have hmem1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    have hmem2 : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    have := Real.monotoneOn_sin hmem1 hmem2 h1
    linarith [h6]
  · have hx' : Real.pi - x < Real.pi / 2 := by linarith
    have hx'' : Real.pi / 6 ≤ Real.pi - x := by linarith
    have hmem1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    have hmem2 : Real.pi - x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    have hmono := Real.monotoneOn_sin hmem1 hmem2 hx''
    rw [← Real.sin_pi_sub]
    linarith [h6]

/-- On the middle band `[N/3, 2N/3]` the Selberg weight is at least `1/4`. -/
lemma wSq_ge_quarter {N n : ℕ} (hN : 0 < N) (h1 : (N : ℝ) / 3 ≤ (n : ℝ))
    (h2 : (n : ℝ) ≤ 2 * (N : ℝ) / 3) : (1 / 4 : ℝ) ≤ wSq N n := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx1 : Real.pi / 6 ≤ Real.pi * (n : ℝ) / (N : ℝ) := by
    have h6 : (1 / 6 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]; linarith
    have := mul_le_mul_of_nonneg_left h6 (le_of_lt hpi)
    calc Real.pi / 6 = Real.pi * (1 / 6) := by ring
      _ ≤ Real.pi * ((n : ℝ) / (N : ℝ)) := this
      _ = Real.pi * (n : ℝ) / (N : ℝ) := by ring
  have hx2 : Real.pi * (n : ℝ) / (N : ℝ) ≤ 5 * Real.pi / 6 := by
    have h6 : (n : ℝ) / (N : ℝ) ≤ (2 : ℝ) / 3 := by
      rw [div_le_iff₀ hNpos]; linarith
    have h3 : (n : ℝ) / (N : ℝ) ≤ (5 : ℝ) / 6 := by linarith
    have := mul_le_mul_of_nonneg_left h3 (le_of_lt hpi)
    calc Real.pi * (n : ℝ) / (N : ℝ) = Real.pi * ((n : ℝ) / (N : ℝ)) := by ring
      _ ≤ Real.pi * (5 / 6) := this
      _ = 5 * Real.pi / 6 := by ring
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) :=
    sin_ge_half_band _ hx1 hx2
  unfold wSq
  have h0 : (0 : ℝ) ≤ Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) := by linarith
  nlinarith [hsin, h0, sq_nonneg (Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) - 1 / 2)]


/-- Pointwise middle-band lower bound for one summand of `cnt N N`. -/
lemma cnt_term_ge_band {N n : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (h1 : (N : ℝ) / 3 ≤ (n : ℝ)) (h2 : (n : ℝ) ≤ 2 * (N : ℝ) / 3) :
    (1 / 16) * (th n * th (N - n)) ≤ th n * th (N - n) * wSq N n * wSq N (N - n) := by
  have hw1 : (1 / 4 : ℝ) ≤ wSq N n := wSq_ge_quarter hN h1 h2
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h1' : (N : ℝ) / 3 ≤ ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]; linarith
  have h2' : ((N - n : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    rw [Nat.cast_sub hn]; linarith
  have hw2 : (1 / 4 : ℝ) ≤ wSq N (N - n) := wSq_ge_quarter hN h1' h2'
  have ha : 0 ≤ th n * th (N - n) := mul_nonneg (th_nonneg n) (th_nonneg (N - n))
  have hprod : (1 / 16 : ℝ) ≤ wSq N n * wSq N (N - n) := by nlinarith
  calc (1 / 16) * (th n * th (N - n)) = (th n * th (N - n)) * (1 / 16) := by ring
    _ ≤ (th n * th (N - n)) * (wSq N n * wSq N (N - n)) :=
        mul_le_mul_of_nonneg_left hprod ha
    _ = th n * th (N - n) * wSq N n * wSq N (N - n) := by ring


/-- Summed middle-band lower bound: the weight `cnt N N` dominates `1/16` of the
Mangoldt mass on the middle third band. -/
lemma cnt_self_ge_band (N : ℕ) (hN : 3 ≤ N) :
    (1 / 16) * (∑ n ∈ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1), th n * th (N - n)) ≤ cnt N N := by
  have hsub : Finset.Ico (N / 3 + 1) (2 * N / 3 + 1) ⊆ Finset.Ico 1 N := by
    intro n hn
    rw [Finset.mem_Ico] at hn ⊢
    constructor <;> omega
  have hstep : ∀ n ∈ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1),
      (1 / 16) * (th n * th (N - n)) ≤ th n * th (N - n) * wSq N n * wSq N (N - n) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    refine cnt_term_ge_band (by omega : 0 < N) (by omega : n ≤ N) ?_ ?_
    · have h3n : 3 * n ≥ N + 1 := by omega
      have h3nR : (3 : ℝ) * (n : ℝ) ≥ (N : ℝ) + 1 := by exact_mod_cast h3n
      linarith
    · have h3n : 3 * n ≤ 2 * N := by omega
      have h3nR : (3 : ℝ) * (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h3n
      linarith
  have hnonneg : ∀ n ∈ Finset.Ico 1 N, n ∉ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1) →
      0 ≤ th n * th (N - n) * wSq N n * wSq N (N - n) := by
    intro n _ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (th_nonneg n) (th_nonneg (N - n)))
      (wSq_nonneg N n)) (wSq_nonneg N (N - n))
  calc (1 / 16) * (∑ n ∈ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1), th n * th (N - n))
      = ∑ n ∈ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1), (1 / 16) * (th n * th (N - n)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.Ico (N / 3 + 1) (2 * N / 3 + 1),
          th n * th (N - n) * wSq N n * wSq N (N - n) := Finset.sum_le_sum hstep
    _ ≤ ∑ n ∈ Finset.Ico 1 N, th n * th (N - n) * wSq N n * wSq N (N - n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = cnt N N := rfl

lemma Ufn_nonneg (N d : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) : 0 ≤ Ufn N d := by
  unfold Ufn
  apply Finset.sum_nonneg
  intro r hr
  have hLe : 0 < Lefn N := Lefn_pos N hN
  have h1 : 0 ≤ |csieve d r| := abs_nonneg _
  have h2 : 0 ≤ ((bad (12 - r) : ℕ) : ℝ) := by positivity
  have h3 : 0 ≤ (N : ℝ) := by positivity
  have h4 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  have h5 : 0 < (Lefn N) ^ (12 - r) := pow_pos hLe _
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) (le_of_lt h5)

lemma Lfn_pos (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) : 0 < Lfn N := by
  have h := Lfn_ge_three N hN
  omega

lemma div_eight_hundred_le (N : ℕ) : 101 * N / 800 ≤ N :=
  Nat.div_le_of_le_mul (by nlinarith)

lemma Lfn_le_log (N : ℕ) : Lfn N ≤ Nat.log 2 N := by
  unfold Lfn
  exact Nat.log_mono_right (div_eight_hundred_le N)



/-! ## W 层分解：主项（r = 0）与尾项 -/

theorem sum_range_succ_shift (d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range d, f (i + 1)) = ∑ r ∈ Finset.Icc 1 d, f r := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma th_apply (n : ℕ) : th n = if Nat.Prime n then Real.log (n : ℝ) else 0 := rfl

/-- The archimedean square weight is strictly positive strictly inside `(0, N)`. -/
lemma wSq_pos {N n : ℕ} (hN : 0 < N) (hn0 : n ≠ 0) (hnN : n < N) : 0 < wSq N n := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn0' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnN' : (n : ℝ) < (N : ℝ) := by exact_mod_cast hnN
  have hx : 0 < Real.pi * (n : ℝ) / (N : ℝ) := by positivity
  have hy : Real.pi * (n : ℝ) / (N : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hN']
    nlinarith [Real.pi_pos]
  unfold wSq
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hx hy) 2

theorem Wfn_split (N d : ℕ) :
    Wfn N d = csieve d 0 * innerSum N d 0 +
      ∑ r ∈ Finset.Icc 1 d, csieve d r * innerSum N d r := by
  rw [Wfn, Finset.sum_range_succ', add_comm]
  exact congrArg (fun t => csieve d 0 * innerSum N d 0 + t)
    (sum_range_succ_shift d (fun r => csieve d r * innerSum N d r))

/-- A prime pair inside the window makes the weighted count strictly positive. -/
lemma cnt_pos_of_pair {N M p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) (hpM : p < M)
    (hM : M ≤ N) (hM0 : 0 < M) (hq : Nat.Prime (M - p)) (hq0 : M - p ≠ 0) :
    0 < cnt N M := by
  have hp_gt : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ M - p := hq.two_le
  have hpmem : p ∈ Finset.Ico 1 M := Finset.mem_Ico.2 ⟨by omega, hpM⟩
  have hqlt : M - p < N := lt_of_lt_of_le (Nat.sub_lt hM0 hp_gt) hM
  have hpN : p < N := lt_of_lt_of_le hpM hM
  have hterm : 0 < th p * th (M - p) * wSq N p * wSq N (M - p) := by
    have h1 : 0 < th p := by
      rw [th_apply, if_pos hp]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have h2 : 0 < th (M - p) := by
      rw [th_apply, if_pos hq]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < M - p))
    have h3 : 0 < wSq N p := wSq_pos hN (by omega) hpN
    have h4 : 0 < wSq N (M - p) := wSq_pos hN hq0 hqlt
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  have hnonneg : ∀ n ∈ Finset.Ico 1 M,
      0 ≤ th n * th (M - n) * wSq N n * wSq N (M - n) := by
    intro n _
    exact mul_nonneg (mul_nonneg (mul_nonneg (th_nonneg n) (th_nonneg _))
      (wSq_nonneg N n)) (wSq_nonneg N _)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hpmem)

/-- The leading sieve coefficient is positive: c 0 = (5/4)^d. -/
lemma csieve_zero (d : ℕ) : csieve d 0 = (5 / 4 : ℝ) ^ d := by
  unfold csieve
  rw [Nat.choose_zero_right]
  push_cast
  rw [pow_zero, mul_one, one_div, ← inv_pow]
  norm_num

/-- The tail of the sieve coefficients is bounded by the full absolute sum. -/
lemma sum_abs_csieve_Icc_le (d : ℕ) :
    ∑ r ∈ Finset.Icc 1 d, |csieve d r| ≤ (3 / 2 : ℝ) ^ d := by
  have h := sum_abs_csieve d
  have hsplit : (∑ r ∈ Finset.range (d + 1), |csieve d r|) =
      |csieve d 0| + ∑ r ∈ Finset.Icc 1 d, |csieve d r| := by
    rw [Finset.sum_range_succ', add_comm]
    exact congrArg (fun t => |csieve d 0| + t)
      (sum_range_succ_shift d (fun r => |csieve d r|))
  rw [hsplit] at h
  have h0 : (0 : ℝ) ≤ |csieve d 0| := abs_nonneg _
  linarith

/-- The W functional dominates its 
 = 0 main term up to the exponential sieve tail. -/
theorem Wfn_lower_bound (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    csieve d 0 * innerSum N d 0 - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      ≤ Wfn N d := by
  rw [Wfn_split N d]
  have hS : |∑ r ∈ Finset.Icc 1 d, csieve d r * innerSum N d r| ≤
      (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    calc |∑ r ∈ Finset.Icc 1 d, csieve d r * innerSum N d r|
        ≤ ∑ r ∈ Finset.Icc 1 d, |csieve d r * innerSum N d r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.Icc 1 d, |csieve d r| * |innerSum N d r| := by
          simp only [abs_mul]
      _ ≤ ∑ r ∈ Finset.Icc 1 d, |csieve d r| * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          exact mul_le_mul_of_nonneg_left (innerSum_abs_le N d r hN) (abs_nonneg _)
      _ = (∑ r ∈ Finset.Icc 1 d, |csieve d r|) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          rw [Finset.sum_mul]
      _ ≤ (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (sum_abs_csieve_Icc_le d) (by positivity)
  have hlow := (abs_le.mp hS).1
  linarith

/-- The truncation error is controlled by replacing each ad count with its trivial bound. -/
theorem Ufn_le_sum (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    Ufn N d ≤ ∑ r ∈ Finset.Icc 1 d,
      |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) ^ 2 / (Lefn N) ^ (12 - r) := by
  unfold Ufn
  refine Finset.sum_le_sum (fun r _ => ?_)
  have hbad : ((bad (12 - r) : ℕ) : ℝ) ≤ ((4 : ℕ) ^ (12 - r) : ℝ) := by
    exact_mod_cast bad_le_pow (12 - r)
  have hLe : 0 < Lefn N := Lefn_pos N hN
  gcongr

/-- The remaining analytic input, isolated: the 
 = 0 main term must beat the truncation error. -/
theorem weighted_bound_of_main_term (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (h : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve d 0 * innerSum N d 0) :
    Ufn N d < Wfn N d := by
  have hW := Wfn_lower_bound N d hN
  linarith

/-- The whole GRH-conditional theorem reduces to the explicit weighted bound. -/
theorem LinnikTwelveWeightedLowerGrh_of_weighted_bound
    (h : forall N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N -> Even N ->
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧
        LinnikTwelveWeightedDev.Ufn N d < LinnikTwelveWeightedDev.Wfn N d) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro _hGRH N hN hEven
  obtain ⟨d, hd7, hd10, hbd⟩ := h N hN hEven
  exact ⟨d, hd7, hd10, hbd⟩

/-- The `r = 0` main sum, rewritten over the `Fin (12 - 0)` tuple type. -/
theorem innerSum_zero (N d : ℕ) :
    innerSum N d 0 =
      ∑ m : Fin (12 - 0) → Fin (Lfn N),
        tupleWeight N (12 - 0) m *
          (if (∑ i, 2 ^ ((m i : ℕ) + 1)) < N then
            cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) := rfl

/-- A single admissible tuple already contributes its weighted `cnt` to the `r = 0` main sum. -/
theorem innerSum_ge_tupleWeight (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (m0 : Fin (12 - 0) → Fin (Lfn N))
    (hS : (∑ i, 2 ^ ((m0 i : ℕ) + 1)) < N) :
    tupleWeight N (12 - 0) m0 * cnt N (N - ∑ i, 2 ^ ((m0 i : ℕ) + 1)) ≤ innerSum N d 0 := by
  rw [innerSum_zero]
  set f : (Fin (12 - 0) → Fin (Lfn N)) → ℝ := fun m =>
    tupleWeight N (12 - 0) m *
      (if (∑ i, 2 ^ ((m i : ℕ) + 1)) < N then
        cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) with hf
  have hm : ∀ m, 0 ≤ f m := by
    intro m
    by_cases h : (∑ i, 2 ^ ((m i : ℕ) + 1)) < N
    · rw [hf]
      simp only [h, if_true]
      exact mul_nonneg (tupleWeight_nonneg N (12 - 0) hN m)
        (cnt_nonneg N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)))
    · rw [hf]
      simp only [h, if_false, mul_zero]
      exact le_refl 0
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := ({m0} : Finset (Fin (12 - 0) → Fin (Lfn N))))
    (t := (Finset.univ : Finset (Fin (12 - 0) → Fin (Lfn N)))) (f := f)
    (Finset.subset_univ _) (fun m _ _ => hm m)
  rw [Finset.sum_singleton] at h
  have hS' : f m0 = tupleWeight N (12 - 0) m0 * cnt N (N - ∑ i, 2 ^ ((m0 i : ℕ) + 1)) := by
    rw [hf]
    simp only [hS, if_true]
  rwa [hS'] at h

/-- The all-zero tuple is admissible and gives an explicit term of the `r = 0` main sum. -/
theorem innerSum_ge_self_term (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    ((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24) ≤ innerSum N d 0 := by
  have hL : 0 < Lfn N := Lfn_pos N hN
  let m0 : Fin (12 - 0) → Fin (Lfn N) := fun _ => ⟨0, hL⟩
  have hsum : (∑ i : Fin (12 - 0), 2 ^ ((m0 i : ℕ) + 1)) = 24 := by
    simp [m0]
  have hS : (∑ i, 2 ^ ((m0 i : ℕ) + 1)) < N := by
    rw [hsum]
    omega
  have h := innerSum_ge_tupleWeight N d hN m0 hS
  have htw : tupleWeight N (12 - 0) m0 = ((1 / 3 : ℝ) / Lefn N) ^ 12 := by
    simp [tupleWeight, m0, wf_one, div_pow, inv_pow]
  rw [hsum, htw] at h
  exact h

/-- The 
 = 0 main term alone already forces a lower bound on Wfn, up to the truncation error. -/
theorem Wfn_ge_self_term (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    csieve d 0 * (((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24))
      - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) ≤ Wfn N d := by
  have hlow := Wfn_lower_bound N d hN
  have hself := innerSum_ge_self_term N d hN
  have hcs : 0 ≤ csieve d 0 := by
    rw [csieve_zero]
    positivity
  have hmul := mul_le_mul_of_nonneg_left hself hcs
  linarith

/-- Uniform shift family: all twelve coordinates equal . -/
theorem innerSum_ge_uniform_shift (N d v : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hv : v < Lfn N) (hS : 12 * 2 ^ (v + 1) < N) :
    (wf (Lfn N) (v + 1) / Lefn N) ^ 12 * cnt N (N - 12 * 2 ^ (v + 1))
      ≤ innerSum N d 0 := by
  have hm0 : ∀ _ : Fin (12 - 0), (⟨v, hv⟩ : Fin (Lfn N)) = ⟨v, hv⟩ := fun _ => rfl
  set m0 : Fin (12 - 0) → Fin (Lfn N) := fun _ => ⟨v, hv⟩ with hm0def
  have hsum : ∑ i, 2 ^ ((m0 i : ℕ) + 1) = 12 * 2 ^ (v + 1) := by
    simp [m0]
  have hS' : ∑ i, 2 ^ ((m0 i : ℕ) + 1) < N := by
    rw [hsum]
    exact hS
  have htw : tupleWeight N (12 - 0) m0 = (wf (Lfn N) (v + 1) / Lefn N) ^ 12 := by
    simp [tupleWeight, m0, Finset.prod_const]
    rw [div_pow]
  have hmain := innerSum_ge_tupleWeight N d hN m0 hS'
  rw [htw, hsum] at hmain
  exact hmain

/-- The twelve identical coordinates of the uniform-shift family carry total weight at most one. -/
theorem sum_uniform_shift_weight_le_one (N : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    ∑ v ∈ Finset.range (Lfn N), (wf (Lfn N) (v + 1) / Lefn N) ^ 12 ≤ 1 := by
  have hL4 : 4 ≤ Lfn N := by
    have := Lfn_ge_five N hN
    omega
  have hquad : Lfn N ≤ (Lfn N - 2) ^ 2 := by
    have h2 : 2 ≤ Lfn N - 2 := by omega
    have hmul : 2 * (Lfn N - 2) ≤ (Lfn N - 2) * (Lfn N - 2) := by
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (Lfn N - 2) h2
    have hle : Lfn N ≤ 2 * (Lfn N - 2) := by omega
    simpa [pow_two] using le_trans hle hmul
  have hpow : (Lfn N - 2) ^ 2 ≤ (Lfn N - 2) ^ 12 := by
    apply pow_le_pow_right₀
    · omega
    · norm_num
  have hnat : Lfn N ≤ (Lfn N - 2) ^ 12 := le_trans hquad hpow
  have hLe : (Lfn N : ℝ) ≤ (Lefn N) ^ 12 := by
    have hcast : (Lfn N : ℝ) ≤ ((Lfn N - 2 : ℕ) : ℝ) ^ 12 := by
      exact_mod_cast hnat
    simpa [Lefn] using hcast
  have hterm : ∀ v ∈ Finset.range (Lfn N),
      (wf (Lfn N) (v + 1) / Lefn N) ^ 12 ≤ (1 / Lefn N) ^ 12 := by
    intro v hv
    have h1 : wf (Lfn N) (v + 1) ≤ 1 := wf_le_one _ _
    have h0 : 0 ≤ wf (Lfn N) (v + 1) := wf_nonneg _ _
    have hPos : 0 < Lefn N := Lefn_pos N hN
    have hdiv : wf (Lfn N) (v + 1) / Lefn N ≤ 1 / Lefn N := by
      exact div_le_div_of_nonneg_right h1 (le_of_lt hPos)
    exact pow_le_pow_left₀ (div_nonneg h0 (le_of_lt hPos)) hdiv 12
  calc ∑ v ∈ Finset.range (Lfn N), (wf (Lfn N) (v + 1) / Lefn N) ^ 12
      ≤ ∑ v ∈ Finset.range (Lfn N), (1 / Lefn N) ^ 12 := Finset.sum_le_sum hterm
    _ = (Lfn N : ℝ) * (1 / Lefn N) ^ 12 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 1 := by
        have hp : (0 : ℝ) < (Lefn N) ^ 12 := pow_pos (Lefn_pos N hN) 12
        rw [div_pow, one_pow, mul_one_div, div_le_one hp]
        exact hLe

/-- A single balanced Goldbach pair already makes the 
 = 0 main sum positive. -/
theorem innerSum_pos_of_goldbach (N d p : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hp : Nat.Prime p) (hpM : p < N - 24)
    (hq : Nat.Prime (N - 24 - p)) :
    0 < innerSum N d 0 := by
  have hN0 : 0 < N := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hMpos : 0 < N - 24 := by omega
  have hMle : N - 24 ≤ N := Nat.sub_le _ _
  have hq0 : N - 24 - p ≠ 0 := by
    have := hq.two_le
    omega
  have hc : 0 < cnt N (N - 24) :=
    cnt_pos_of_pair hN0 hp hpM hMle hMpos hq hq0
  have hw : (0 : ℝ) < ((1 / 3 : ℝ) / Lefn N) ^ 12 := by
    have hP : 0 < Lefn N := Lefn_pos N hN
    exact pow_pos (div_pos (by norm_num) hP) 12
  have hpos : (0:ℝ) < ((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24) := mul_pos hw hc
  exact lt_of_lt_of_le hpos (innerSum_ge_self_term N d hN)

/-- The all-ones shift is already below N for every admissible N. -/
theorem twelve_pow_shift_lt (N : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    12 * 2 ^ (Lfn N - 2) < N := by
  have hL2 : 2 ≤ Lfn N := by
    have := Lfn_ge_three N hN
    omega
  have hpow : 2 ^ (Lfn N - 2) * 4 = 2 ^ Lfn N := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_add]
    congr 1
    omega
  have hlog : 2 ^ Lfn N ≤ 101 * N / 800 := by
    simpa [Lfn] using Nat.pow_log_le_self 2 (by omega : 101 * N / 800 ≠ 0)
  calc 12 * 2 ^ (Lfn N - 2) = 3 * (2 ^ (Lfn N - 2) * 4) := by ring
    _ = 3 * 2 ^ Lfn N := by rw [hpow]
    _ ≤ 3 * (101 * N / 800) := Nat.mul_le_mul_left 3 hlog
    _ < N := by omega

/-- Every admissible shift contributes to the main sum, so their total is at most innerSum. -/
theorem sum_shift_family_filtered_le_innerSum (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    ∑ v ∈ (Finset.range (Lfn N)).filter (fun v => 12 * 2 ^ (v + 1) < N),
        (wf (Lfn N) (v + 1) / Lefn N) ^ 12 * cnt N (N - 12 * 2 ^ (v + 1)) ≤ innerSum N d 0 := by
  let W : ℕ → ℝ := fun v =>
    (wf (Lfn N) (v + 1) / Lefn N) ^ 12 * cnt N (N - 12 * 2 ^ (v + 1))
  let u : Fin (Lfn N) → (Fin (12 - 0) → Fin (Lfn N)) := fun v _ => v
  let g : (Fin (12 - 0) → Fin (Lfn N)) → ℝ := fun m =>
    tupleWeight N (12 - 0) m *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
  have hu : ∀ v : Fin (Lfn N), g (u v) =
      if 12 * 2 ^ ((v : ℕ) + 1) < N then W (v : ℕ) else 0 := by
    intro v
    have htw : tupleWeight N (12 - 0) (u v) = (wf (Lfn N) ((v : ℕ) + 1) / Lefn N) ^ 12 := by
      simp [u, tupleWeight, Finset.prod_const]
      rw [div_pow]
    have hsum : (∑ i, 2 ^ ((u v i : ℕ) + 1)) = 12 * 2 ^ ((v : ℕ) + 1) := by
      simp [u]
    simp only [g]
    rw [htw, hsum]
    by_cases hp : 12 * 2 ^ ((v : ℕ) + 1) < N
    · rw [if_pos hp, if_pos hp]
    · rw [if_neg hp, if_neg hp]
      simp
  have hinj : Function.Injective u := by
    intro a b h
    have h0 := congrFun h (⟨0, by norm_num⟩ : Fin (12 - 0))
    simpa [u] using h0
  have hg : ∀ m, 0 ≤ g m := by
    intro m
    have h1 : 0 ≤ tupleWeight N (12 - 0) m := tupleWeight_nonneg N (12 - 0) hN m
    have h2 : 0 ≤ (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N
        then cnt N (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) := by
      by_cases h : ∑ i, 2 ^ ((m i : ℕ) + 1) < N
      · rw [if_pos h]
        exact cnt_nonneg N _
      · rw [if_neg h]
    exact mul_nonneg h1 h2
  have hconv : (∑ v ∈ (Finset.range (Lfn N)).filter (fun v => 12 * 2 ^ (v + 1) < N), W v)
      = ∑ v : Fin (Lfn N), g (u v) := by
    rw [Finset.sum_filter]
    rw [← Fin.sum_univ_eq_sum_range
      (fun v : ℕ => if 12 * 2 ^ (v + 1) < N then W v else 0) (Lfn N)]
    exact Finset.sum_congr rfl (fun v _ => (hu v).symm)
  rw [hconv]
  calc ∑ v : Fin (Lfn N), g (u v)
      = ∑ m ∈ (Finset.univ : Finset (Fin (Lfn N))).image u, g m := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ ∑ m ∈ Finset.univ, g m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (by intro x _ _; exact hg x)
    _ = innerSum N d 0 := by
        rw [innerSum_zero]

/-- The 
 = 0 term alone bounds csieve d 0 * innerSum from below explicitly. -/
theorem csieve_zero_mul_innerSum_ge (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24)
      ≤ csieve d 0 * innerSum N d 0 := by
  have hz : csieve d 0 = (5 / 4 : ℝ) ^ d := csieve_zero d
  have hself := innerSum_ge_self_term N d hN
  have hpos : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d := by positivity
  calc (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24)
      = (5 / 4 : ℝ) ^ d * (((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24)) := by ring
    _ ≤ (5 / 4 : ℝ) ^ d * innerSum N d 0 := mul_le_mul_of_nonneg_left hself hpos
    _ = csieve d 0 * innerSum N d 0 := by rw [hz]

/-- A purely explicit count inequality is enough for the weighted bound. -/
theorem weighted_bound_of_pair_count (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (h : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / Lefn N) ^ 12 * cnt N (N - 24)) :
    Ufn N d < Wfn N d := by
  refine weighted_bound_of_main_term N d hN ?_
  exact lt_of_lt_of_le h (csieve_zero_mul_innerSum_ge N d hN)

/-- A finite family of Goldbach pairs contributes to the weighted count. -/
theorem cnt_ge_sum_pairs (N M : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < M) :
    ∑ p ∈ S, th p * th (M - p) * wSq N p * wSq N (M - p) ≤ cnt N M := by
  have hsub : S ⊆ Finset.Ico 1 M := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    exact Finset.mem_Ico.2 ⟨by omega, hSM p hp⟩
  have hnonneg : ∀ n ∈ Finset.Ico 1 M, n ∉ S →
      0 ≤ th n * th (M - n) * wSq N n * wSq N (M - n) := by
    intro n _ _
    have h1 : 0 ≤ th n := th_nonneg n
    have h2 : 0 ≤ th (M - n) := th_nonneg (M - n)
    have h3 : 0 ≤ wSq N n := wSq_nonneg N n
    have h4 : 0 ≤ wSq N (M - n) := wSq_nonneg N (M - n)
    positivity
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg

/-- With logarithms of both primes in place of the von Mangoldt weights. -/
theorem cnt_ge_sum_pairs_log (N M : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < M)
    (hSp : ∀ p ∈ S, Nat.Prime (M - p)) :
    ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) * wSq N p * wSq N (M - p)
      ≤ cnt N M := by
  refine le_trans ?_ (cnt_ge_sum_pairs N M S hS hSM)
  apply Finset.sum_le_sum
  intro p hp
  rw [th_apply, th_apply, if_pos (hS p hp), if_pos (hSp p hp)]

/-- Middle-band pairs: each one contributes at least log p · log (M - p) / 16. -/
theorem cnt_self_ge_middle_logsum (M : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hSp : ∀ p ∈ S, Nat.Prime (M - p))
    (hlo : ∀ p ∈ S, (M : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (M : ℝ) / 3) :
    (1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) ≤ cnt M M := by
  have hSM : ∀ p ∈ S, p < M := by
    intro p hp
    have hpM : (p : ℝ) < (M : ℝ) := by
      have h1 := hhi p hp
      have h2 : (0:ℝ) < (M : ℝ) := by exact_mod_cast hM
      nlinarith
    exact_mod_cast hpM
  have hbase := cnt_ge_sum_pairs_log M M S hS hSM hSp
  refine le_trans ?_ hbase
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpM : p < M := hSM p hp
  have hpcast : ((M - p : ℕ) : ℝ) = (M : ℝ) - (p : ℝ) := by
    have hle : p ≤ M := le_of_lt hpM
    rw [Nat.cast_sub hle]
  have hlogp : 0 ≤ Real.log (p : ℝ) := by
    apply Real.log_nonneg
    have : (1:ℕ) ≤ p := (hS p hp).one_lt.le
    exact_mod_cast this
  have hlogq : 0 ≤ Real.log ((M - p : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1:ℕ) ≤ M - p := (hSp p hp).one_lt.le
    exact_mod_cast this
  have hA : 0 ≤ Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) := mul_nonneg hlogp hlogq
  have hw1 : (1 / 4 : ℝ) ≤ wSq M p := wSq_ge_quarter (N := M) (n := p) hM (hlo p hp) (hhi p hp)
  have hb1 : (M : ℝ) / 3 ≤ ((M - p : ℕ) : ℝ) := by
    rw [hpcast]; nlinarith [hhi p hp]
  have hb2 : ((M - p : ℕ) : ℝ) ≤ 2 * (M : ℝ) / 3 := by
    rw [hpcast]; nlinarith [hlo p hp]
  have hw2 : (1 / 4 : ℝ) ≤ wSq M (M - p) := wSq_ge_quarter (N := M) (n := M - p) hM hb1 hb2
  have hw12 : (1 / 4 : ℝ) * (1 / 4) ≤ wSq M p * wSq M (M - p) := by
    have h1 : (0:ℝ) ≤ 1/4 := by norm_num
    have h2 : (0:ℝ) ≤ wSq M p := wSq_nonneg M p
    exact mul_le_mul hw1 hw2 h1 h2
  have hmul := mul_le_mul_of_nonneg_left hw12 hA
  nlinarith [hmul]

/-- General middle-band bound for a pair family. -/
theorem cnt_ge_middle_logsum (N M : ℕ) (hN : 0 < N) (hMle : M ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hSM : ∀ p ∈ S, p < M)
    (hSp : ∀ p ∈ S, Nat.Prime (M - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ ((M - p : ℕ) : ℝ))
    (hhiq : ∀ p ∈ S, ((M - p : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3) :
    (1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) ≤ cnt N M := by
  have hbase := cnt_ge_sum_pairs_log N M S hS hSM hSp
  refine le_trans ?_ hbase
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hlogp : 0 ≤ Real.log (p : ℝ) := by
    apply Real.log_nonneg
    have : (1:ℕ) ≤ p := (hS p hp).one_lt.le
    exact_mod_cast this
  have hlogq : 0 ≤ Real.log ((M - p : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : (1:ℕ) ≤ M - p := (hSp p hp).one_lt.le
    exact_mod_cast this
  have hA : 0 ≤ Real.log (p : ℝ) * Real.log ((M - p : ℕ) : ℝ) := mul_nonneg hlogp hlogq
  have hw1 : (1 / 4 : ℝ) ≤ wSq N p := wSq_ge_quarter (N := N) (n := p) hN (hlo p hp) (hhi p hp)
  have hw2 : (1 / 4 : ℝ) ≤ wSq N (M - p) :=
    wSq_ge_quarter (N := N) (n := M - p) hN (hloq p hp) (hhiq p hp)
  have hw12 : (1 / 4 : ℝ) * (1 / 4) ≤ wSq N p * wSq N (M - p) := by
    have h1 : (0:ℝ) ≤ 1/4 := by norm_num
    have h2 : (0:ℝ) ≤ wSq N p := wSq_nonneg N p
    exact mul_le_mul hw1 hw2 h1 h2
  have hmul := mul_le_mul_of_nonneg_left hw12 hA
  nlinarith [hmul]

/-- The middle-band log-sum bound implies the pair-count inequality. -/
theorem weighted_bound_of_middle_logsum (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / Lefn N) ^ 12
        * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ))) :
    Ufn N d < Wfn N d := by
  have hNpos : 0 < N := by omega
  have hMle : N - 24 ≤ N := by omega
  have hcnt := cnt_ge_middle_logsum N (N - 24) hNpos hMle S hS hSM hSp hlo hhi hloq hhiq
  have hK : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / Lefn N) ^ 12 := by
    have h1 : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d := pow_nonneg (by norm_num) d
    have h2 : (0 : ℝ) ≤ (1 / 3 : ℝ) / Lefn N :=
      div_nonneg (by norm_num) (le_of_lt (Lefn_pos N hN))
    exact mul_nonneg h1 (pow_nonneg h2 12)
  have hmul := mul_le_mul_of_nonneg_left hcnt hK
  exact weighted_bound_of_pair_count N d hN (lt_of_lt_of_le h hmul)

/-- A middle-band pair family gives a lower bound for the main sum. -/
theorem innerSum_ge_pair_logsum (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) :
    ((1 / 3 : ℝ) / Lefn N) ^ 12
      * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ))
      ≤ innerSum N d 0 := by
  have hNpos : 0 < N := by omega
  have hMle : N - 24 ≤ N := by omega
  have hcnt := cnt_ge_middle_logsum N (N - 24) hNpos hMle S hS hSM hSp hlo hhi hloq hhiq
  have hinner := innerSum_ge_self_term N d hN
  have hk : (0 : ℝ) ≤ ((1 / 3 : ℝ) / Lefn N) ^ 12 :=
    pow_nonneg (div_nonneg (by norm_num) (le_of_lt (Lefn_pos N hN))) 12
  have hmul := mul_le_mul_of_nonneg_left hcnt hk
  exact le_trans hmul hinner

/-- The r = 0 main term beats the truncation error, given the pair family. -/
theorem Wfn_ge_pair_logsum (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) :
    csieve d 0
      * (((1 / 3 : ℝ) / Lefn N) ^ 12
        * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))
      - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) ≤ Wfn N d := by
  have hlow := Wfn_lower_bound N d hN
  have hP := innerSum_ge_pair_logsum N d hN S hS hSM hSp hlo hhi hloq hhiq
  have hc : (0 : ℝ) ≤ csieve d 0 := by
    rw [csieve_zero]
    positivity
  have hmul := mul_le_mul_of_nonneg_left hP hc
  linarith

/-- A crude but explicit upper bound for the truncation term. -/
theorem Ufn_le_const (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    Ufn N d ≤ (4 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have hbase := Ufn_le_sum N d hN
  refine le_trans hbase ?_
  have h5 : 5 ≤ Lfn N := Lfn_ge_five N hN
  have h3n : 3 ≤ Lfn N - 2 := by omega
  have hLe3 : (3 : ℝ) ≤ Lefn N := by
    unfold Lefn
    exact_mod_cast h3n
  have hLe1 : (1 : ℝ) ≤ Lefn N := by linarith
  have hLepos : (0 : ℝ) < Lefn N := by linarith
  have hlog : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hsq : (0 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
    positivity
  have hmain : ∀ r ∈ Finset.Icc 1 d,
      |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / (Lefn N) ^ (12 - r)
        ≤ |csieve d r| * (4 : ℝ) ^ 12 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    intro r hr
    have hc : (0 : ℝ) ≤ |csieve d r| := abs_nonneg _
    have hden1 : (1 : ℝ) ≤ (Lefn N) ^ (12 - r) := one_le_pow₀ hLe1
    have hdenpos : (0 : ℝ) < (Lefn N) ^ (12 - r) := pow_pos hLepos _
    have hpow : ((4 : ℕ) ^ (12 - r) : ℝ) ≤ (4 : ℝ) ^ 12 := by
      have hcast : ((4 : ℕ) ^ (12 - r) : ℝ) = (4 : ℝ) ^ (12 - r) := by
        push_cast
        ring
      rw [hcast]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hA : (0 : ℝ) ≤ |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
      have h1 : (0 : ℝ) ≤ ((4 : ℕ) ^ (12 - r) : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg hc h1) hlog
    have hstep1 : |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
        / (Lefn N) ^ (12 - r)
        ≤ |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
      rw [div_le_iff₀ hdenpos]
      nlinarith [hA, hden1]
    have hstep2 : |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
        ≤ |csieve d r| * (4 : ℝ) ^ 12 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
      have hB : (0 : ℝ) ≤ |csieve d r| * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := mul_nonneg hc hlog
      nlinarith [hB, hpow]
    exact le_trans hstep1 hstep2
  calc
    ∑ r ∈ Finset.Icc 1 d, |csieve d r| * ((4 : ℕ) ^ (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / (Lefn N) ^ (12 - r)
        ≤ ∑ r ∈ Finset.Icc 1 d, |csieve d r| * (4 : ℝ) ^ 12 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := Finset.sum_le_sum hmain
    _ = (4 : ℝ) ^ 12 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (∑ r ∈ Finset.Icc 1 d, |csieve d r|) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ ≤ (4 : ℝ) ^ 12 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (3 / 2 : ℝ) ^ d := by
          have hsum := sum_abs_csieve_Icc_le d
          have h1 : (0 : ℝ) ≤ (4 : ℝ) ^ 12 := by positivity
          exact mul_le_mul_of_nonneg_left hsum (mul_nonneg h1 hlog)
    _ = (4 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by ring

/-- Sharp error bound: with `d ≤ 11` every cell has `j = 12 - r ≥ 1`, so the
`Le`-denominators turn `4 ^ j` into `4 / Le`. -/
theorem Ufn_le_sharp2 (N d : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (hd : d ≤ 11) :
    Ufn N d ≤ (4 / Lefn N) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have hL : 0 < Lefn N := Lefn_pos N hN
  have h4 : 4 ≤ Lefn N := by
    have h56 : 56 ≤ Lfn N := Lfn_ge_56 N hN
    have h4n : 4 ≤ Lfn N - 2 := by omega
    unfold Lefn
    exact_mod_cast h4n
  have hX : 0 ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) ≤ Real.log (N : ℝ) := by
      have h2 : (1 : ℝ) ≤ (N : ℝ) := by
        have hNpos : 1 ≤ N := by omega
        exact_mod_cast hNpos
      exact Real.log_nonneg h2
    positivity
  calc Ufn N d
      = ∑ r ∈ Finset.Icc 1 d,
          |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
            / (Lefn N) ^ (12 - r) := rfl
    _ ≤ ∑ r ∈ Finset.Icc 1 d,
          |csieve d r| * ((4 / Lefn N) * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum ?_
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrd : r ≤ d := (Finset.mem_Icc.mp hr).2
        have hj1 : 1 ≤ 12 - r := by omega
        have hb : ((bad (12 - r) : ℕ) : ℝ) ≤ (4 / Lefn N) * (Lefn N) ^ (12 - r) :=
          le_trans (by exact_mod_cast bad_le_pow (12 - r))
            (pow_two_le_div_mul_pow N (12 - r) hj1 h4)
        have hc : (0 : ℝ) ≤ |csieve d r| := abs_nonneg _
        have hden : (0 : ℝ) < (Lefn N) ^ (12 - r) := pow_pos hL _
        have hnum : |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
            ≤ |csieve d r| * ((4 / Lefn N) * (Lefn N) ^ (12 - r))
              * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          exact mul_le_mul_of_nonneg_left hb hc
        have hlhs : |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
              / (Lefn N) ^ (12 - r)
            = (|csieve d r| * ((bad (12 - r) : ℕ) : ℝ)
                * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) / (Lefn N) ^ (12 - r) := by
          ring
        have hrhs : |csieve d r| * ((4 / Lefn N) * ((N : ℝ) * Real.log (N : ℝ) ^ 2))
            = (|csieve d r| * ((4 / Lefn N) * (Lefn N) ^ (12 - r))
                * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) / (Lefn N) ^ (12 - r) := by
          field_simp
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ = (4 / Lefn N) * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          * ∑ r ∈ Finset.Icc 1 d, |csieve d r| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro r hr
        ring
    _ ≤ (4 / Lefn N) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (3 / 2 : ℝ) ^ d := by
        have hsum := sum_abs_csieve_Icc_le d
        have hcoef : (0 : ℝ) ≤ (4 / Lefn N) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hsum hcoef
        linarith [hmul]
    _ = (4 / Lefn N) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
        ring

/-- Sharper explicit bound for `Ufn`: every cell with at least two coordinates has
binary weight `< 12` only in at most `4^9` ways, and the `Le`-denominators only help. -/
lemma Ufn_le_sharp (N d : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    Ufn N d ≤ (4 : ℝ) ^ 9 * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have hL : 0 < Lefn N := Lefn_pos N hN
  have hlog : 0 ≤ Real.log (N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      have hNpos : 1 ≤ N := by omega
      exact_mod_cast hNpos
    exact Real.log_nonneg h2
  have hbase : 0 ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hbad : ∀ j : ℕ, j ≤ 11 → bad j ≤ 4 ^ 9 := by
    intro j hj11
    have hc := bad_le_cell j
    by_cases h : 10 ≤ j
    · have h1 : j + 1 ≤ 4 ^ 9 := by norm_num; omega
      simpa [h] using le_trans hc (by simpa [h] using h1)
    · have h1 : 4 ^ j ≤ 4 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa [h] using le_trans hc (by simpa [h] using h1)
  calc Ufn N d
      = ∑ r ∈ Finset.Icc 1 d,
          |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
            / (Lefn N) ^ (12 - r) := rfl
    _ ≤ ∑ r ∈ Finset.Icc 1 d,
          |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hb : ((bad (12 - r) : ℕ) : ℝ) ≤ (4 : ℝ) ^ 9 := by
          exact_mod_cast hbad (12 - r) (by omega)
        have hc : 0 ≤ |csieve d r| := abs_nonneg _
        have hle1 : (1 : ℝ) ≤ (Lefn N) ^ (12 - r) := by
          have : (1 : ℝ) ≤ Lefn N := by
            have h3 : (3 : ℝ) ≤ Lefn N := by
              have := Lfn_ge_five N hN
              unfold Lefn
              have : (3 : ℕ) ≤ Lfn N - 2 := by omega
              exact_mod_cast this
            linarith
          exact one_le_pow₀ this
        have hden : 0 < (Lefn N) ^ (12 - r) := pow_pos hL _
        have hstep : |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
            / (Lefn N) ^ (12 - r)
            ≤ |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          rw [div_le_iff₀ hden]
          have hmono : |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
              ≤ |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (Lefn N) ^ (12 - r) := by
            have h1 : |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) ≤ |csieve d r| * ((4 : ℝ) ^ 9) := by
              exact mul_le_mul_of_nonneg_left hb hc
            calc |csieve d r| * ((bad (12 - r) : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2
                = (|csieve d r| * ((bad (12 - r) : ℕ) : ℝ)) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by ring
              _ ≤ (|csieve d r| * ((4 : ℝ) ^ 9)) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
                  exact mul_le_mul_of_nonneg_right h1 hbase
              _ ≤ (|csieve d r| * ((4 : ℝ) ^ 9)) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (Lefn N) ^ (12 - r) := by
                  have hnn : 0 ≤ |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by positivity
                  calc (|csieve d r| * ((4 : ℝ) ^ 9)) * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
                      = |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by ring
                    _ ≤ |csieve d r| * ((4 : ℝ) ^ 9) * ((N : ℝ) * Real.log (N : ℝ) ^ 2) * (Lefn N) ^ (12 - r) := by
                        exact le_mul_of_one_le_right hnn hle1
          linarith
        linarith
    _ = ∑ r ∈ Finset.Icc 1 d, |csieve d r| * ((4 : ℝ) ^ 9 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl ?_
        intro r _; ring
    _ = (∑ r ∈ Finset.Icc 1 d, |csieve d r|) * ((4 : ℝ) ^ 9 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        rw [Finset.sum_mul]
    _ ≤ ((3 / 2 : ℝ) ^ d) * ((4 : ℝ) ^ 9 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
        have hsum : ∑ r ∈ Finset.Icc 1 d, |csieve d r| ≤ (3 / 2 : ℝ) ^ d := by
          have hall := sum_abs_csieve d
          have hsplit := sum_abs_csieve_Icc_le d
          linarith
        exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (4 : ℝ) ^ 9 * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by ring

/-- Final sufficient condition: one explicit inequality on the middle-band pair family. -/
theorem weighted_bound_of_density (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : ((4 : ℝ) ^ 12 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
    Ufn N d < Wfn N d := by
  have hupper := Ufn_le_const N d hN
  have hE : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d := by positivity
    have h2 : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      have hsq : (0 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
      positivity
    exact mul_nonneg h1 h2
  have herr : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      ≤ ((4 : ℝ) ^ 12 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    nlinarith [hupper, hE]
  have hP : Ufn N d
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))
        - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    nlinarith [herr, h]
  have hlower := Wfn_ge_pair_logsum N d hN S hS hSM hSp hlo hhi hloq hhiq
  exact lt_of_lt_of_le hP hlower

/-- Same sufficient condition, but with the sharp error constant `4^9` from `Ufn_le_sharp`. -/
theorem weighted_bound_of_density_sharp (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : ((4 : ℝ) ^ 9 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
    Ufn N d < Wfn N d := by
  have hupper := Ufn_le_sharp N d hN
  have hE : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d := by positivity
    have h2 : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      have hsq : (0 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
      positivity
    exact mul_nonneg h1 h2
  have herr : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      ≤ ((4 : ℝ) ^ 9 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    nlinarith [hupper, hE]
  have hP : Ufn N d
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))
        - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    nlinarith [herr, h]
  have hlower := Wfn_ge_pair_logsum N d hN S hS hSM hSp hlo hhi hloq hhiq
  exact lt_of_lt_of_le hP hlower

/-- The additive character e(α) = exp(2πiα). -/
def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ)) * Complex.I)

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  have h : e x * e (-x) = 1 := by
    rw [← e_add, add_neg_cancel, e_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

/-- The weighted exponential sum S(α) = Σ_{1 ≤ n ≤ N} th n · e(nα). -/
def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Finset.Ico 1 (N + 1), (th n : ℂ) * e ((n : ℝ) * α)

lemma S_zero (N : ℕ) : S N 0 = (((∑ n ∈ Finset.Ico 1 (N + 1), th n) : ℝ) : ℂ) := by
  have h : S N 0 = ∑ n ∈ Finset.Ico 1 (N + 1), (th n : ℂ) := by
    unfold S
    apply Finset.sum_congr rfl
    intro n _
    simp [e_zero]
  rw [h]
  push_cast
  rfl

lemma norm_S_le (N : ℕ) (α : ℝ) :
    ‖S N α‖ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), th n := by
  calc ‖S N α‖ ≤ ∑ n ∈ Finset.Ico 1 (N + 1), ‖(th n : ℂ) * e ((n : ℝ) * α)‖ := by
        simpa [S] using norm_sum_le (Finset.Ico 1 (N + 1)) (fun n => (th n : ℂ) * e ((n : ℝ) * α))
    _ = ∑ n ∈ Finset.Ico 1 (N + 1), th n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, Complex.norm_real, e_norm, mul_one]
        exact abs_of_nonneg (th_nonneg n)

lemma norm_S_sq_le (N : ℕ) (α : ℝ) :
    ‖S N α‖ ^ 2 ≤ (∑ n ∈ Finset.Ico 1 (N + 1), th n) ^ 2 := by
  have h := norm_S_le N α
  have h0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (N + 1), th n :=
    Finset.sum_nonneg (fun n _ => th_nonneg n)
  nlinarith [h, h0, norm_nonneg (S N α)]

/-- Sharp version of the density reduction: the error is `(1 + 4/Le) (3/2)^d N log^2 N`. -/
theorem weighted_bound_of_density_sharp2 (N d : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (hd : d ≤ 11) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : (1 + 4 / Lefn N) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
    Ufn N d < Wfn N d := by
  have hupper := Ufn_le_sharp2 N d hN hd
  have hlog : (0 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      have hNpos : 1 ≤ N := by omega
      exact_mod_cast hNpos
    exact Real.log_nonneg h2
  have hX : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hXpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d := by positivity
    exact mul_nonneg h1 hX
  have herr : Ufn N d + (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      ≤ (1 + 4 / Lefn N) * ((3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)) := by
    nlinarith [hupper, hXpos]
  have hP : Ufn N d
      < csieve d 0
        * (((1 / 3 : ℝ) / Lefn N) ^ 12
          * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))
        - (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    nlinarith [herr, h]
  have hlower := Wfn_ge_pair_logsum N d hN S hS hSM hSp hlo hhi hloq hhiq
  exact lt_of_lt_of_le hP hlower

/-- Middle-band Goldbach mass with Selberg weights, as it appears in the paper. -/
def Pband (N d : ℕ) (S : Finset ℕ) : ℝ :=
  ((1 / 3 : ℝ) / Lefn N) ^ 12
    * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ))

/-- The paper-shaped sufficient condition: with `d = 7` the combined constant `(1 + 4/Le)(3/2)^7`
is at most `19.8665`, so the main-arc inequality with the published constant implies `U < W`. -/
theorem major_arc_suffices_seven (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : (39733 : ℝ) / 2000 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve 7 0 * Pband N 7 S) :
    Ufn N 7 < Wfn N 7 := by
  have hlog : (0 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by
      have hNpos : 1 ≤ N := by omega
      exact_mod_cast hNpos
    exact Real.log_nonneg h2
  have hX : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have h56 := Lfn_ge_56 N hN
  have h2L : (2 : ℕ) ≤ Lfn N := by omega
  have h54 : (54 : ℝ) ≤ Lefn N := by
    unfold Lefn
    have hcast : (((Lfn N - 2 : ℕ)) : ℝ) = (Lfn N : ℝ) - 2 := by
      rw [Nat.cast_sub h2L]
      norm_num
    rw [hcast]
    have h56r : (56 : ℝ) ≤ (Lfn N : ℝ) := by exact_mod_cast h56
    linarith
  have hLe : (0 : ℝ) < Lefn N := by linarith
  have hdiv : 4 / Lefn N ≤ (2 : ℝ) / 27 := by
    rw [div_le_iff₀ hLe]
    nlinarith [h54]
  have hA : ((3 : ℝ) / 2) ^ 7 = (2187 : ℝ) / 128 := by norm_num
  have hcoef : (1 + 4 / Lefn N) * ((3 : ℝ) / 2) ^ 7 ≤ (39733 : ℝ) / 2000 := by
    rw [hA]
    nlinarith [hdiv]
  have h' : (1 + 4 / Lefn N) * (3 / 2 : ℝ) ^ 7 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve 7 0 * Pband N 7 S := by
    nlinarith [hcoef, hX, h]
  exact weighted_bound_of_density_sharp2 N 7 hN (by norm_num) S hS hSM hSp hlo hhi hloq hhiq h'


/-- The combined constant `(1 + 4/Le)(3/2)^7` is below the published 19.8665. -/
theorem coef_le_paper (N : ℕ) (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) :
    (1 + 4 / Lefn N) * (3 / 2 : ℝ) ^ 7 ≤ (39733 : ℝ) / 2000 := by
  have h56 : 56 ≤ Lfn N := Lfn_ge_56 N hN
  have hL : (54 : ℝ) ≤ Lefn N := by
    have h2 : 2 ≤ Lfn N := by omega
    unfold Lefn
    have : 54 ≤ Lfn N - 2 := by omega
    exact_mod_cast this
  have hLpos : (0 : ℝ) < Lefn N := by linarith
  have h4 : 4 / Lefn N ≤ 4 / 54 := by
    gcongr
  have hpow : (3 / 2 : ℝ) ^ 7 = 2187 / 128 := by norm_num
  nlinarith [h4, hpow]

/-- The paper-shaped hypothesis (with 19.8665 and `Pband`) implies the `innerSum` hypothesis. -/
theorem inner_sum_of_major_arc (N : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hSM : ∀ p ∈ S, p < N - 24)
    (hSp : ∀ p ∈ S, Nat.Prime (N - 24 - p))
    (hlo : ∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ))
    (hhi : ∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3)
    (hloq : ∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ))
    (hhiq : ∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3)
    (h : (39733 : ℝ) / 2000 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve 7 0 * Pband N 7 S) :
    (1 + 4 / Lefn N) * (3 / 2 : ℝ) ^ 7 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      < csieve 7 0 * innerSum N 7 0 := by
  have hP : Pband N 7 S ≤ innerSum N 7 0 :=
    innerSum_ge_pair_logsum N 7 hN S hS hSM hSp hlo hhi hloq hhiq
  have hc0 : (0 : ℝ) < csieve 7 0 := by
    unfold csieve
    norm_num
  have h1 : csieve 7 0 * Pband N 7 S ≤ csieve 7 0 * innerSum N 7 0 :=
    mul_le_mul_of_nonneg_left hP (le_of_lt hc0)
  have hNlog : (0 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  have hcoef := coef_le_paper N hN
  have h2 : (1 + 4 / Lefn N) * (3 / 2 : ℝ) ^ 7 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
      ≤ (39733 : ℝ) / 2000 * ((N : ℝ) * Real.log (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef hNlog
  linarith [h, h1, h2]

end Conjectures.Goldbach.LinnikTwelveWeightedDev

namespace Conjectures.Goldbach

/-- End-to-end reduction for the platform statement: the analytic main-term input suffices. -/
theorem LinnikTwelveWeightedLowerGrh_of_main_term
    (h : forall N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N -> Even N ->
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧
        LinnikTwelveWeightedDev.Ufn N d +
            (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) <
          LinnikTwelveWeightedDev.csieve d 0 * LinnikTwelveWeightedDev.innerSum N d 0) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro hGRH N hN hEven
  obtain ⟨d, hd7, hd10, hmain⟩ := h N hN hEven
  exact ⟨d, hd7, hd10, LinnikTwelveWeightedDev.weighted_bound_of_main_term N d hN hmain⟩

/-- The lower bound reduces to an explicit inequality on the middle-band pair count. -/
theorem LinnikTwelveWeightedLowerGrh_of_pair_count
    (h : forall N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N -> Even N ->
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧
        LinnikTwelveWeightedDev.Ufn N d +
            (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2) <
          (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12
            * LinnikTwelveWeightedDev.cnt N (N - 24)) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro hGRH N hN hEven
  obtain ⟨d, hd7, hd10, hpair⟩ := h N hN hEven
  exact ⟨d, hd7, hd10, LinnikTwelveWeightedDev.weighted_bound_of_pair_count N d hN hpair⟩

/-- The whole GRH statement follows from an explicit middle-band pair-log-sum bound. -/
theorem LinnikTwelveWeightedLowerGrh_of_middle_logsum
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ ∃ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, p < N - 24) ∧
        (∀ p ∈ S, Nat.Prime (N - 24 - p)) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ)) ∧
        (∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ)) ∧
        (∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        LinnikTwelveWeightedDev.Ufn N d +
            (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          < (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12
            * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ))) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  refine LinnikTwelveWeightedLowerGrh_of_pair_count ?_
  intro N hN hEven
  obtain ⟨d, hd7, hd10, S, hS, hSM, hSp, hlo, hhi, hloq, hhiq, hineq⟩ := h N hN hEven
  have hNpos : 0 < N := by omega
  have hMle : N - 24 ≤ N := by omega
  have hcnt := LinnikTwelveWeightedDev.cnt_ge_middle_logsum N (N - 24) hNpos hMle S hS hSM hSp hlo hhi hloq hhiq
  have hK : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d * ((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12 := by
    have h1 : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ d := pow_nonneg (by norm_num) d
    have h2 : (0 : ℝ) ≤ (1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N :=
      div_nonneg (by norm_num) (le_of_lt (LinnikTwelveWeightedDev.Lefn_pos N hN))
    exact mul_nonneg h1 (pow_nonneg h2 12)
  exact ⟨d, hd7, hd10, lt_of_lt_of_le hineq (mul_le_mul_of_nonneg_left hcnt hK)⟩

/-- The last interface: a middle-band pair family with enough log-mass closes the GRH statement. -/
theorem LinnikTwelveWeightedLowerGrh_of_density
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ ∃ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, p < N - 24) ∧
        (∀ p ∈ S, Nat.Prime (N - 24 - p)) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ)) ∧
        (∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ)) ∧
        (∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        ((4 : ℝ) ^ 12 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          < LinnikTwelveWeightedDev.csieve d 0
            * (((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12
              * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro _hGRH N hN hEven
  obtain ⟨d, hd7, hd10, S, hS, hSM, hSp, hlo, hhi, hloq, hhiq, hineq⟩ := h N hN hEven
  exact ⟨d, hd7, hd10,
    LinnikTwelveWeightedDev.weighted_bound_of_density N d hN S hS hSM hSp hlo hhi hloq hhiq hineq⟩


theorem LinnikTwelveWeightedLowerGrh_of_density_sharp
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ ∃ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, p < N - 24) ∧
        (∀ p ∈ S, Nat.Prime (N - 24 - p)) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ)) ∧
        (∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ)) ∧
        (∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        ((4 : ℝ) ^ 9 + 1) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          < LinnikTwelveWeightedDev.csieve d 0
            * (((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12
              * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro _hGRH N hN hEven
  obtain ⟨d, hd7, hd10, S, hS, hSM, hSp, hlo, hhi, hloq, hhiq, hineq⟩ := h N hN hEven
  exact ⟨d, hd7, hd10,
    LinnikTwelveWeightedDev.weighted_bound_of_density_sharp N d hN S hS hSM hSp hlo hhi hloq hhiq hineq⟩

theorem LinnikTwelveWeightedLowerGrh_of_density_sharp2
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ ∃ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, p < N - 24) ∧
        (∀ p ∈ S, Nat.Prime (N - 24 - p)) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ)) ∧
        (∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ)) ∧
        (∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (1 + 4 / LinnikTwelveWeightedDev.Lefn N) * (3 / 2 : ℝ) ^ d * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          < LinnikTwelveWeightedDev.csieve d 0
            * (((1 / 3 : ℝ) / LinnikTwelveWeightedDev.Lefn N) ^ 12
              * ((1 / 16 : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) * Real.log ((N - 24 - p : ℕ) : ℝ)))) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro _hGRH N hN hEven
  obtain ⟨d, hd7, hd10, S, hS, hSM, hSp, hlo, hhi, hloq, hhiq, hineq⟩ := h N hN hEven
  have hd11 : d ≤ 11 := by omega
  exact ⟨d, hd7, hd10,
    LinnikTwelveWeightedDev.weighted_bound_of_density_sharp2 N d hN hd11 S hS hSM hSp hlo hhi hloq hhiq hineq⟩
theorem LinnikTwelveWeightedLowerGrh_of_major_arc_seven
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∃ S : Finset ℕ,
        (∀ p ∈ S, Nat.Prime p) ∧ (∀ p ∈ S, p < N - 24) ∧
        (∀ p ∈ S, Nat.Prime (N - 24 - p)) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (p : ℝ)) ∧
        (∀ p ∈ S, (p : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (∀ p ∈ S, (N : ℝ) / 3 ≤ (((N - 24 - p : ℕ)) : ℝ)) ∧
        (∀ p ∈ S, (((N - 24 - p : ℕ)) : ℝ) ≤ 2 * (N : ℝ) / 3) ∧
        (39733 : ℝ) / 2000 * ((N : ℝ) * Real.log (N : ℝ) ^ 2)
          < LinnikTwelveWeightedDev.csieve 7 0 * LinnikTwelveWeightedDev.Pband N 7 S) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) := by
  intro _hGRH N hN hEven
  obtain ⟨S, hS, hSM, hSp, hlo, hhi, hloq, hhiq, hineq⟩ := h N hN hEven
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  exact LinnikTwelveWeightedDev.major_arc_suffices_seven N hN S hS hSM hSp hlo hhi hloq hhiq hineq



theorem weighted_bound_of_inner_sum_seven (N : ℕ)
    (hN : (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N)
    (h : (1 + 4 / LinnikTwelveWeightedDev.Lefn N) * (3 / 2 : ℝ) ^ 7 *
        ((N : ℝ) * Real.log (N : ℝ) ^ 2) <
      LinnikTwelveWeightedDev.csieve 7 0 * LinnikTwelveWeightedDev.innerSum N 7 0) :
    LinnikTwelveWeightedDev.Ufn N 7 < LinnikTwelveWeightedDev.Wfn N 7 := by
  have hu := LinnikTwelveWeightedDev.Ufn_le_sharp2 N 7 hN (by norm_num)
  have hw := LinnikTwelveWeightedDev.Wfn_lower_bound N 7 hN
  have hle : (0 : ℝ) ≤ 4 / LinnikTwelveWeightedDev.Lefn N := by
    have := LinnikTwelveWeightedDev.Lefn_pos N hN
    positivity
  nlinarith [hu, hw, h]

theorem LinnikTwelveWeightedLowerGrh_of_inner_sum_seven
    (h : ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      (1 + 4 / LinnikTwelveWeightedDev.Lefn N) * (3 / 2 : ℝ) ^ 7 *
          ((N : ℝ) * Real.log (N : ℝ) ^ 2) <
        LinnikTwelveWeightedDev.csieve 7 0 * LinnikTwelveWeightedDev.innerSum N 7 0) :
(∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W)
 := by
  intro _hGRH N hN hEven
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  exact weighted_bound_of_inner_sum_seven N hN (h N hN hEven)

end Conjectures.Goldbach
