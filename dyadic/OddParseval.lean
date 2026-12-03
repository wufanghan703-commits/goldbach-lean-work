import OddChars

/-! ## Parseval identity for odd Dirichlet characters -/

namespace OddCharEnergy

open Finset

variable {n : ℕ} [NeZero n]

lemma units_mul_inv_eq_one {a b : (ZMod n)ˣ} :
    ((↑(a * b⁻¹) : ZMod n) = 1) ↔ a = b := by
  rw [Units.val_eq_one, mul_inv_eq_one]

lemma units_neg_one_coe : ((↑(-1 : (ZMod n)ˣ)) : ZMod n) = -1 := by
  simp

lemma units_neg_neg (a : (ZMod n)ˣ) : - - a = a := by
  ext
  simp

lemma units_mul_inv_eq_neg_one {a b : (ZMod n)ˣ} :
    ((↑(a * b⁻¹) : ZMod n) = -1) ↔ a = -b := by
  have key : ∀ x y : (ZMod n)ˣ, x * y⁻¹ = -1 ↔ x = -y := by
    intro x y
    constructor
    · intro h
      calc x = x * y⁻¹ * y := by group
        _ = (-1 : (ZMod n)ˣ) * y := by rw [h]
        _ = -y := by
            ext
            simp [Units.val_mul, Units.val_neg, neg_one_mul]
    · intro h
      have h1 : (-y) * y⁻¹ = (-1 : (ZMod n)ˣ) := by
        calc (-y) * y⁻¹ = -(y * y⁻¹) := by
              ext
              simp [Units.val_mul, Units.val_neg, neg_mul]
          _ = -1 := by
              rw [mul_inv_cancel]
      rw [h, h1]
  constructor
  · intro h
    have h1 : a * b⁻¹ = -1 := Units.ext (by rw [h, units_neg_one_coe])
    exact (key a b).mp h1
  · intro h
    have h1 : a * b⁻¹ = -1 := (key a b).mpr h
    rw [h1, units_neg_one_coe]

lemma units_neg_eq_iff (a b : (ZMod n)ˣ) : (a = -b) ↔ (b = -a) := by
  constructor
  · intro h
    rw [h, units_neg_neg]
  · intro h
    rw [h, units_neg_neg]

lemma sum_ite_eq_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (F : ι → ℂ) :
    (∑ b : ι, F b * (if a = b then (1 : ℂ) else 0)) = F a := by
  have h : (∑ b : ι, F b * (if a = b then (1 : ℂ) else 0))
      = ∑ b : ι, (if b = a then F b else 0) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : b = a
    · rw [if_pos hb.symm, if_pos hb, mul_one]
    · rw [if_neg (fun hc => hb hc.symm), if_neg hb, mul_zero]
  rw [h, Finset.sum_ite_eq']
  simp

lemma sum_ite_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι] [Neg ι] (a : ι) (F : ι → ℂ)
    (hiff : ∀ b : ι, (a = -b) ↔ (b = -a)) :
    (∑ b : ι, F b * (if a = -b then (1 : ℂ) else 0)) = F (-a) := by
  have h : (∑ b : ι, F b * (if a = -b then (1 : ℂ) else 0))
      = ∑ b : ι, (if b = -a then F b else 0) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : b = -a
    · rw [if_pos ((hiff b).mpr hb), if_pos hb, mul_one]
    · rw [if_neg (fun hc => hb ((hiff b).mp hc)), if_neg hb, mul_zero]
  rw [h, Finset.sum_ite_eq']
  simp

theorem odd_parseval (f : (ZMod n)ˣ → ℝ) :
    (∑ χ : DirichletCharacter ℂ n,
        (if χ (-1) = -1 then 1 else 0) *
          ((∑ a : (ZMod n)ˣ, (f a : ℂ) * (χ : ZMod n → ℂ) (↑a)) *
            (∑ b : (ZMod n)ˣ, (f b : ℂ) * (χ : ZMod n → ℂ) (↑(b⁻¹)))))
      = ((n.totient : ℂ) / 2) *
          ((∑ a : (ZMod n)ˣ, (f a : ℂ)^2) -
            (∑ a : (ZMod n)ˣ, (f a : ℂ) * (f (-a) : ℂ))) := by
  have hexpand : ∀ χ : DirichletCharacter ℂ n,
      (∑ a : (ZMod n)ˣ, (f a : ℂ) * (χ : ZMod n → ℂ) (↑a)) *
        (∑ b : (ZMod n)ˣ, (f b : ℂ) * (χ : ZMod n → ℂ) (↑(b⁻¹)))
      = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) * (χ : ZMod n → ℂ) (↑(a * b⁻¹)) := by
    intro χ
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have h : (χ : ZMod n → ℂ) (↑(a * b⁻¹)) =
        (χ : ZMod n → ℂ) (↑a) * (χ : ZMod n → ℂ) (↑(b⁻¹)) := by
      rw [Units.val_mul]
      exact χ.map_mul (↑a) (↑(b⁻¹))
    rw [h]
    ring
  have hinner : ∀ a b : (ZMod n)ˣ,
      (∑ χ : DirichletCharacter ℂ n,
          (if χ (-1) = -1 then 1 else 0) * (χ : ZMod n → ℂ) (↑(a * b⁻¹)))
      = ((n.totient : ℂ) / 2) * ((if a = b then 1 else 0) - (if a = -b then 1 else 0)) := by
    intro a b
    have hconv : (∑ χ : DirichletCharacter ℂ n,
          (if χ (-1) = -1 then 1 else 0) * (χ : ZMod n → ℂ) (↑(a * b⁻¹)))
        = ∑ χ : DirichletCharacter ℂ n,
            (if χ (-1) = -1 then (χ : ZMod n → ℂ) (↑(a * b⁻¹)) else 0) := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      by_cases hχ : χ (-1) = -1
      · rw [if_pos hχ, if_pos hχ, one_mul]
      · rw [if_neg hχ, if_neg hχ, zero_mul]
    have hi1 : (if ((↑(a * b⁻¹) : ZMod n) = 1) then (1 : ℂ) else 0) = (if a = b then (1 : ℂ) else 0) := by
      by_cases hab : a = b
      · rw [if_pos (units_mul_inv_eq_one.mpr hab), if_pos hab]
      · rw [if_neg (fun h => hab (units_mul_inv_eq_one.mp h)), if_neg hab]
    have hi2 : (if ((↑(a * b⁻¹) : ZMod n) = -1) then (1 : ℂ) else 0) = (if a = -b then (1 : ℂ) else 0) := by
      by_cases hab : a = -b
      · rw [if_pos (units_mul_inv_eq_neg_one.mpr hab), if_pos hab]
      · rw [if_neg (fun h => hab (units_mul_inv_eq_neg_one.mp h)), if_neg hab]
    rw [hconv, sum_odd_indicator, hi1, hi2]
  have hdiag : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
        (f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0))
      = ∑ a : (ZMod n)ˣ, (f a : ℂ)^2 := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (∑ b : (ZMod n)ˣ, (f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0))
        = (f a : ℂ) * (∑ b : (ZMod n)ˣ, (f b : ℂ) * (if a = b then (1 : ℂ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    rw [h1, sum_ite_eq_left, pow_two]
  have hoff : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
        (f a : ℂ) * (f b : ℂ) * (if a = -b then (1 : ℂ) else 0))
      = ∑ a : (ZMod n)ˣ, (f a : ℂ) * (f (-a) : ℂ) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (∑ b : (ZMod n)ˣ, (f a : ℂ) * (f b : ℂ) * (if a = -b then (1 : ℂ) else 0))
        = (f a : ℂ) * (∑ b : (ZMod n)ˣ, (f b : ℂ) * (if a = -b then (1 : ℂ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    rw [h1, sum_ite_eq_neg a (fun b => (f b : ℂ)) (units_neg_eq_iff a)]
  calc
    (∑ χ : DirichletCharacter ℂ n,
        (if χ (-1) = -1 then 1 else 0) *
          ((∑ a : (ZMod n)ˣ, (f a : ℂ) * (χ : ZMod n → ℂ) (↑a)) *
            (∑ b : (ZMod n)ˣ, (f b : ℂ) * (χ : ZMod n → ℂ) (↑(b⁻¹)))))
        = ∑ χ : DirichletCharacter ℂ n,
            (if χ (-1) = -1 then 1 else 0) *
              (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                (f a : ℂ) * (f b : ℂ) * (χ : ZMod n → ℂ) (↑(a * b⁻¹))) := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [hexpand χ]
    _ = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ, ∑ χ : DirichletCharacter ℂ n,
          (if χ (-1) = -1 then 1 else 0) *
            ((f a : ℂ) * (f b : ℂ) * (χ : ZMod n → ℂ) (↑(a * b⁻¹))) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
    _ = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) *
            (∑ χ : DirichletCharacter ℂ n,
              (if χ (-1) = -1 then 1 else 0) * (χ : ZMod n → ℂ) (↑(a * b⁻¹))) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          ring
    _ = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) *
            (((n.totient : ℂ) / 2) *
              ((if a = b then 1 else 0) - (if a = -b then 1 else 0))) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [hinner a b]
    _ = ((n.totient : ℂ) / 2) *
          ((∑ a : (ZMod n)ˣ, (f a : ℂ)^2) -
            (∑ a : (ZMod n)ˣ, (f a : ℂ) * (f (-a) : ℂ))) := by
          have hdist : ∀ a b : (ZMod n)ˣ,
              (f a : ℂ) * (f b : ℂ) * (((n.totient : ℂ) / 2) *
                  ((if a = b then 1 else 0) - (if a = -b then 1 else 0)))
              = ((n.totient : ℂ) / 2) *
                  ((f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0) -
                    (f a : ℂ) * (f b : ℂ) * (if a = -b then (1 : ℂ) else 0)) := by
            intro a b
            ring
          have hA : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                (f a : ℂ) * (f b : ℂ) *
                  (((n.totient : ℂ) / 2) * (if a = b then (1 : ℂ) else 0)))
              = ((n.totient : ℂ) / 2) * (∑ a : (ZMod n)ˣ, (f a : ℂ)^2) := by
            have hcongr : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                  (f a : ℂ) * (f b : ℂ) * (((n.totient : ℂ) / 2) * (if a = b then (1 : ℂ) else 0)))
                = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                    ((n.totient : ℂ) / 2) * ((f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0)) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              ring
            rw [hcongr]
            simp only [← Finset.mul_sum]
            rw [hdiag]
          have hB : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                (f a : ℂ) * (f b : ℂ) *
                  (((n.totient : ℂ) / 2) * (if a = -b then (1 : ℂ) else 0)))
              = ((n.totient : ℂ) / 2) * (∑ a : (ZMod n)ˣ, (f a : ℂ) * (f (-a) : ℂ)) := by
            have hcongr : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                  (f a : ℂ) * (f b : ℂ) * (((n.totient : ℂ) / 2) * (if a = -b then (1 : ℂ) else 0)))
                = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                    ((n.totient : ℂ) / 2) * ((f a : ℂ) * (f b : ℂ) * (if a = -b then (1 : ℂ) else 0)) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              ring
            rw [hcongr]
            simp only [← Finset.mul_sum]
            rw [hoff]
          simp only [hdist, mul_sub]
          simp only [Finset.sum_sub_distrib]
          rw [hA, hB]

/-- Pair-mass form: the reflected mass `Σ_a f(a) f(-a)` is the total mass minus
the odd-character energy scaled by `2/φ(n)`.  This is the algebraic form used by
the ``odd-character interference'' route: a small odd-character average forces a
large reflected (Goldbach) mass. -/
theorem odd_pair_mass (f : (ZMod n)ˣ → ℝ) (hphi : (n.totient : ℂ) ≠ 0) :
    (∑ a : (ZMod n)ˣ, (f a : ℂ) * (f (-a) : ℂ))
      = (∑ a : (ZMod n)ˣ, (f a : ℂ)^2)
        - (2 / (n.totient : ℂ)) *
          (∑ χ : DirichletCharacter ℂ n,
            (if χ (-1) = -1 then (1 : ℂ) else 0) *
              ((∑ a : (ZMod n)ˣ, (f a : ℂ) * χ ↑a) *
               (∑ b : (ZMod n)ˣ, (f b : ℂ) * χ ↑(b⁻¹)))) := by
  have h := odd_parseval f
  rw [h]
  have hc : (2 / (n.totient : ℂ)) * ((n.totient : ℂ) / 2) = 1 := by
    field_simp
  rw [← mul_assoc, hc, one_mul]
  ring

/-- Expansion of the squared character sum: `(sum_a f a chi a) * (sum_b f b chi b^-1)`
as a double sum over `(a,b)`. -/
theorem expand_square (χ : DirichletCharacter ℂ n) (f : (ZMod n)ˣ → ℝ) :
    (∑ a : (ZMod n)ˣ, (f a : ℂ) * χ ↑a) * (∑ b : (ZMod n)ˣ, (f b : ℂ) * χ ↑(b⁻¹))
      = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) * χ (↑(a * b⁻¹)) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have h : (χ : ZMod n → ℂ) (↑(a * b⁻¹))
      = (χ : ZMod n → ℂ) (↑a) * (χ : ZMod n → ℂ) (↑(b⁻¹)) := by
    rw [Units.val_mul]
    exact χ.map_mul (↑a) (↑(b⁻¹))
  rw [h]
  ring

/-- **Total character energy**: summing over *all* characters gives the exact
identity `sum_chi |S_chi|^2 = phi(n) * sum_a f(a)^2` (orthogonality, no analysis). -/
theorem total_energy (f : (ZMod n)ˣ → ℝ) :
    (∑ χ : DirichletCharacter ℂ n,
        (∑ a : (ZMod n)ˣ, (f a : ℂ) * χ ↑a) *
          (∑ b : (ZMod n)ˣ, (f b : ℂ) * χ ↑(b⁻¹)))
      = (n.totient : ℂ) * (∑ a : (ZMod n)ˣ, (f a : ℂ) ^ 2) := by
  haveI hne : NeZero (Monoid.exponent (ZMod n)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI hroot : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ)
  calc (∑ χ : DirichletCharacter ℂ n,
        (∑ a : (ZMod n)ˣ, (f a : ℂ) * χ ↑a) *
          (∑ b : (ZMod n)ˣ, (f b : ℂ) * χ ↑(b⁻¹)))
      = ∑ χ : DirichletCharacter ℂ n, ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) * χ (↑(a * b⁻¹)) :=
        Finset.sum_congr rfl (fun χ _ => expand_square χ f)
    _ = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ, ∑ χ : DirichletCharacter ℂ n,
          (f a : ℂ) * (f b : ℂ) * χ (↑(a * b⁻¹)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
          (f a : ℂ) * (f b : ℂ) * (if a = b then (n.totient : ℂ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        have hsum0 : (∑ χ : DirichletCharacter ℂ n, χ ((↑(a * b⁻¹)) : ZMod n))
            = if ((↑(a * b⁻¹)) : ZMod n) = 1 then (n.totient : ℂ) else 0 :=
          DirichletCharacter.sum_characters_eq (R := ℂ) ((↑(a * b⁻¹)) : ZMod n)
        have hiff : ((↑(a * b⁻¹) : ZMod n) = 1) ↔ a = b := by rw [units_mul_inv_eq_one]
        rw [← Finset.mul_sum, hsum0]
        by_cases h : a = b
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h1 => h (hiff.mp h1)), if_neg h]
    _ = (n.totient : ℂ) * (∑ a : (ZMod n)ˣ, (f a : ℂ) ^ 2) := by
        have hd : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
              (f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0))
            = (∑ a : (ZMod n)ˣ, (f a : ℂ) ^ 2) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_eq_single a]
          · rw [if_pos rfl]; ring
          · intro b _ hb
            rw [if_neg (fun h : a = b => hb h.symm)]
            ring
          · intro h
            exact absurd (Finset.mem_univ a) h
        calc (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
              (f a : ℂ) * (f b : ℂ) * (if a = b then (n.totient : ℂ) else 0))
            = (n.totient : ℂ) * (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                (f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0)) := by
              have hcongr : (∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                    (f a : ℂ) * (f b : ℂ) * (if a = b then (n.totient : ℂ) else 0))
                  = ∑ a : (ZMod n)ˣ, ∑ b : (ZMod n)ˣ,
                      (n.totient : ℂ) *
                        ((f a : ℂ) * (f b : ℂ) * (if a = b then (1 : ℂ) else 0)) := by
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
                by_cases h : a = b
                · rw [if_pos h, if_pos h]; ring
                · rw [if_neg h, if_neg h]; ring
              rw [hcongr]
              simp only [← Finset.mul_sum]
            _ = (n.totient : ℂ) * (∑ a : (ZMod n)ˣ, (f a : ℂ) ^ 2) := by rw [hd]

end OddCharEnergy
