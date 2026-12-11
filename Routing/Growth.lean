import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Weighted growth from a near-cover

This is the clipped-deficit step in section 3 of Diagonal.md.
It uses the Plünnecke–Ruzsa inequality from Mathlib, following Rahil
Banthia's additive routing approach. The hypothesis below permits missing
residues. The result is uniform in the ambient finite abelian group.
-/
namespace DiagonalGrowth
open Finset Real
open scoped Pointwise NNRat

noncomputable def deficit (P a : ℕ) : ℝ :=
  max 0 (Real.log ((P : ℝ) / a) - 1/100)

private theorem scale_drop {n k : ℝ} (hn : 0 < n) (hk : 0 < k)
    (h : 704*k ≤ n) :
    1 - 1/(2*k) ≤ (n / (n+66)) ^ (16/3 : ℝ) := by
  have hp : 0 < n/(n+66) := by positivity
  have hlog : -(66 / n) ≤ Real.log (n/(n+66)) := by
    have b := Real.one_sub_inv_le_log_of_pos hp
    rw [inv_div, add_div, div_self hn.ne'] at b
    linarith
  have h₁ : 352 / n ≤ 1 / (2*k) := by
    rw [div_le_div_iff₀ hn (by positivity)]
    linarith
  rw [Real.rpow_def_of_pos hp]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [show 352/n = (66/n)*(16/3) by ring] at h₁
  linarith only [hlog, h₁]

private theorem dissipate {a b k : ℝ} (hk : 1 ≤ k)
    (h : a ≤ k * (a-b)) : max 0 b ≤ (1-1/k) * max 0 a := by
  have kp : 0 < k := by linarith
  apply max_le
  · exact mul_nonneg (sub_nonneg.mpr ((div_le_one kp).mpr hk)) (le_max_left _ _)
  · apply le_of_mul_le_mul_left _ kp
    rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel kp.ne']
    have h' := mul_le_mul_of_nonneg_left (le_max_right 0 a) (sub_nonneg.mpr hk)
    linarith only [h,h']

private theorem near_log {p c : ℝ} (hp : 0 < p) (hc : 100*p ≤ 101*c) :
    0 < c ∧ Real.log p - 1/100 ≤ Real.log c := by
  have h : 0 < c := by linarith
  refine ⟨h, ?_⟩
  have h₁ : p/c ≤ 101/100 := by
    rw [div_le_iff₀ h]
    linarith
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp h)
  rw [Real.log_div hp.ne' h.ne'] at h₂
  linarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- P is the reference size. It may be the order of the group. -/
theorem growth {n k P : ℕ} (hk : 0 < k) (hp : 0 < P) (hcost : 704*k ≤ n)
    {A T : Finset G} (ha : A.Nonempty)
    (hcover : 100 * P ≤ 101 * (k • T - k • T).card) :
    (A + T).Nonempty ∧
      deficit P (A + T).card * ((n : ℝ) + 66) ^ (16/3 : ℝ) ≤
        deficit P A.card * (n : ℝ) ^ (16/3 : ℝ) := by
  have hc : 100 * (P : ℝ) ≤ 101 * ((k • T - k • T).card : ℝ) := by
    exact_mod_cast hcover
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  obtain ⟨hd,hlog⟩ := near_log hp' hc
  have ht : T.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, nsmul_empty hk.ne', empty_sub, card_empty,
      Nat.cast_zero] at hd
    exact (lt_irrefl _ hd)
  refine ⟨ha.add ht, ?_⟩
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hb : (0 : ℝ) < (A+T).card := by exact_mod_cast (ha.add ht).card_pos
  have hpr := (NNRat.cast_le (K := ℝ)).mpr
    (Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha T k k)
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hpr
  have hlt := Real.log_le_log hd hpr
  rw [Real.log_mul (by positivity) ha'.ne', Real.log_pow, Real.log_div hb.ne' ha'.ne',
    Nat.cast_add] at hlt
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc' : 704 * (k : ℝ) ≤ n := by exact_mod_cast hcost
  have hfrac : deficit P (A+T).card ≤
      (1 - 1/(2*(k : ℝ))) * deficit P A.card := by
    unfold deficit
    apply dissipate (by linarith)
    rw [Real.log_div hp'.ne' ha'.ne', Real.log_div hp'.ne' hb.ne']
    linarith only [hlt,hlog]
  have h := hfrac.trans (mul_le_mul_of_nonneg_right
    (scale_drop hn (by linarith) hc') (le_max_left _ _))
  rw [Real.div_rpow hn.le (by positivity), div_mul_eq_mul_div] at h
  rw [mul_comm (deficit P A.card)]
  exact (le_div_iff₀ (by positivity)).mp h

/-- The exact cardinal bound in section 2 suffices, in both directions. -/
theorem both {n k P : ℕ} (hk : 0 < k) (hp : 0 < P) (hcost : 704*k ≤ n)
    {A T : Finset G} (ha : A.Nonempty)
    (hcover : (2^53-1) * P ≤ 2^53 * (k • T - k • T).card) :
    ∀ U ∈ ({T,-T} : Finset (Finset G)), (A + U).Nonempty ∧
      deficit P (A + U).card * ((n : ℝ) + 66) ^ (16/3 : ℝ) ≤
        deficit P A.card * (n : ℝ) ^ (16/3 : ℝ) := by
  intro U hu
  apply growth hk hp hcost ha
  have hc : 100 * P ≤ 101 * (k • T - k • T).card := by omega
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact hc
  · rw [neg_nsmul, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact hc

#print axioms growth
#print axioms both
end DiagonalGrowth
