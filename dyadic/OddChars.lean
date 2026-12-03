import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The odd-character kernel on `(ZMod n)ˣ`

For a modulus `n ≥ 1`, the sum of `χ x` over the *odd* Dirichlet characters vanishes unless
`x = ±1`, where it equals `± n.totient / 2`.  This is the kernel of the "odd part" of the
character energy; it is the arithmetic input behind the identity
`(2/φ) Σ_{χ odd} |Σ_a f a χ a|² = Σ_a f a² − Σ_a f a f(-a)`.
-/

open Finset

namespace OddCharEnergy

variable {n : ℕ} [NeZero n]

/-- A complex Dirichlet character takes the value `±1` at `-1`. -/
lemma char_neg_one (χ : DirichletCharacter ℂ n) : χ (-1) = 1 ∨ χ (-1) = -1 :=
  DirichletCharacter.even_or_odd χ

/-- `2 · 1_{χ odd}` equals `1 - χ(-1)`. -/
lemma two_mul_indicator (χ : DirichletCharacter ℂ n) (x : ZMod n) :
    (2 : ℂ) * (if χ (-1) = -1 then χ x else 0) = χ x - χ (-1) * χ x := by
  rcases char_neg_one χ with h | h
  · have hne : (1 : ℂ) ≠ -1 := by norm_num
    rw [h, if_neg hne]
    ring
  · rw [if_pos h, h]
    ring

/-- The odd-character kernel: `Σ_{χ odd} χ x = (φ/2) (1_{x=1} - 1_{x=-1})`. -/
theorem sum_odd_characters (x : ZMod n) :
    ∑ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = -1)), χ x
      = ((n.totient : ℂ) / 2) *
          ((if x = 1 then (1 : ℂ) else 0) - (if x = -1 then (1 : ℂ) else 0)) := by
  have hfilter :
      ∑ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ n => χ (-1) = -1)), χ x
        = ∑ χ : DirichletCharacter ℂ n, (if χ (-1) = -1 then χ x else 0) := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hdouble :
      (2 : ℂ) * ∑ χ : DirichletCharacter ℂ n, (if χ (-1) = -1 then χ x else 0)
        = ∑ χ : DirichletCharacter ℂ n, (χ x - χ (-1) * χ x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun χ _ => two_mul_indicator χ x)
  have hneg :
      (∑ χ : DirichletCharacter ℂ n, χ (-1) * χ x)
        = ∑ χ : DirichletCharacter ℂ n, χ (-x) := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [← map_mul, neg_one_mul]
  haveI hne : NeZero (Monoid.exponent (ZMod n)ˣ) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  haveI hroot : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ)
  have htot :
      (2 : ℂ) * ∑ χ : DirichletCharacter ℂ n, (if χ (-1) = -1 then χ x else 0)
        = (if x = 1 then (n.totient : ℂ) else 0) - (if x = -1 then (n.totient : ℂ) else 0) := by
    rw [hdouble, Finset.sum_sub_distrib, hneg,
      DirichletCharacter.sum_characters_eq (R := ℂ) (a := x),
      DirichletCharacter.sum_characters_eq (R := ℂ) (a := -x)]
    have hB : (if (-x) = 1 then (n.totient : ℂ) else 0)
        = (if x = -1 then (n.totient : ℂ) else 0) := by
      by_cases hx : x = -1
      · rw [hx]
        simp
      · have h' : (-x) ≠ 1 := fun hh => hx (neg_eq_iff_eq_neg.mp hh)
        rw [if_neg h', if_neg hx]
    rw [hB]
  have hrhs :
      (if x = 1 then (n.totient : ℂ) else 0) - (if x = -1 then (n.totient : ℂ) else 0)
        = (n.totient : ℂ) *
            ((if x = 1 then (1 : ℂ) else 0) - (if x = -1 then (1 : ℂ) else 0)) := by
    split_ifs <;> ring
  have hS :
      ∑ χ : DirichletCharacter ℂ n, (if χ (-1) = -1 then χ x else 0)
        = ((n.totient : ℂ) *
            ((if x = 1 then (1 : ℂ) else 0) - (if x = -1 then (1 : ℂ) else 0))) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
    exact htot.trans hrhs
  rw [hS]
  ring

/-- Kernel form used by the Parseval expansion: the indicator form of the odd-character sum. -/
theorem sum_odd_indicator (x : ZMod n) :
    ∑ χ : DirichletCharacter ℂ n, (if χ (-1) = -1 then χ x else 0)
      = ((n.totient : ℂ) / 2) *
          ((if x = 1 then (1 : ℂ) else 0) - (if x = -1 then (1 : ℂ) else 0)) := by
  rw [← Finset.sum_filter]
  exact sum_odd_characters x

end OddCharEnergy
