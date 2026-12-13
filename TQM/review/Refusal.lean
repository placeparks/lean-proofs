import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# A necessary inspection limit for protecting truthful capped refusals

Fix a treated-arm size L, a truthful control count and cap K. A deterministic
policy sees only the reported treated count t and the first min(K,L-t) binary
findings in a uniform order. It may ignore a suffix to implement early stops.
Positions of h hidden defects are modeled as uniform h-subsets of the L-t
positions, numbered from zero. The hypotheses below are finite count bounds.

This proof assumes the *stronger* one-omission guard at every truthful
capped refusal. The published-screen guard alone does not imply that hypothesis.
The extra two-omission condition is separate. Neither the proposed attaining
construction nor numerical population power is certified in this file.

Research direction by Hannan Shoukat. Review argument and Lean code by OpenAI Codex.
-/

namespace TQM.Refusal
open Finset

abbrev Policy := ℕ → List Bool → Bool

def trace (L K t : ℕ) (s : Finset ℕ) : List Bool :=
  (List.range (min K (L-t))).map (fun i => decide (i ∈ s))

def honest (f : Policy) (L K t : ℕ) := f t (trace L K t ∅)

def accepts (f : Policy) (L K t h : ℕ) : Finset (Finset ℕ) :=
  (powersetCard h (range (L-t))).filter (fun s => f t (trace L K t s) = true)

/-- Every placement wholly outside the observed prefix mimics a clean record. -/
theorem hidden_tail (f : Policy) (L K t h : ℕ) (ht : honest f L K t = true) :
    (L-t-K).choose h ≤ (accepts f L K t h).card := by
  have sub : Ico K (L-t) ⊆ range (L-t) := by
    intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2
  rw [← Nat.card_Ico K (L-t), ← card_powersetCard]
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨powersetCard_mono sub hs, ?_⟩
  have eq : trace L K t s = trace L K t ∅ := by
    unfold trace
    apply List.map_congr_left
    intro i hi
    have low := (lt_min_iff.mp (List.mem_range.mp hi)).1
    have hn : i ∉ s := fun hmem =>
      (not_le_of_gt low) (mem_Ico.mp ((mem_powersetCard.mp hs).1 hmem)).1
    simp [hn]
  rw [eq]
  exact ht

/-- Only the single-omission part of the stronger guard is needed. -/
def Protect (f : Policy) (L K : ℕ) : Prop :=
  ∀ t < L, honest f L K (t+1) = false → 20 * (accepts f L K t 1).card ≤ L-t

def Within (f : Policy) (L K J : ℕ) : Prop :=
  ∀ t ≤ L, honest f L K t = true → t ≤ J

def NonemptyCredit (f : Policy) (L K : ℕ) : Prop :=
  ∃ t ≤ L, honest f L K t = true

/-- No interval assumption on the accepted treated counts is needed. -/
theorem last_credit (f : Policy) (L K : ℕ) (guard : Protect f L K)
    (exists_pass : NonemptyCredit f L K) :
    ∃ t ≤ L, honest f L K t = true ∧ 19 * (L-t) ≤ 20 * K := by
  let a := (range (L+1)).filter (fun t => honest f L K t = true)
  obtain ⟨u,hu,hpass⟩ := exists_pass
  have ha : a.Nonempty := ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),hpass⟩⟩
  let t := a.max' ha
  have hm : t ∈ a := a.max'_mem ha
  obtain ⟨hmem,ht⟩ := mem_filter.mp hm
  have hl : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hmem)
  refine ⟨t,hl,ht,?_⟩
  by_cases hlt : t < L
  · have fail : honest f L K (t+1) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have next : t+1 ∈ a := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
      exact (Nat.not_succ_le_self t) (a.le_max' _ next)
    have lower := hidden_tail f L K t 1 ht
    rw [Nat.choose_one_right] at lower
    have upper := guard t hlt fail
    omega
  · omega

theorem necessary (f : Policy) (L K J : ℕ) (guard : Protect f L K)
    (within : Within f L K J) (exists_pass : NonemptyCredit f L K) :
    19 * (L-J) ≤ 20 * K := by
  obtain ⟨t,hl,ht,hk⟩ := last_credit f L K guard exists_pass
  have := within t hl ht
  omega

/-- At the v2 boundary J, two more true defects incur the 1/1000 local allowance. -/
def TwoLimit (f : Policy) (L K J : ℕ) : Prop :=
  1000 * (accepts f L K J 2).card ≤ (L-J).choose 2

theorem two_obstruction (f : Policy) (L K J : ℕ)
    (local_limit : TwoLimit f L K J) (pass : honest f L K J = true) :
    1000 * (L-J-K).choose 2 ≤ (L-J).choose 2 :=
  le_trans (Nat.mul_le_mul_left 1000 (hidden_tail f L K J 2 pass)) local_limit

/-- The quadratic full-information screen at C=40 has cutoff J=20. -/
theorem cutoff40 (t : ℕ) :
    52*(40+t)+90 ≤ (4*40-5*t)^2 ↔ t ≤ 20 := by
  constructor
  · intro h
    by_contra hbad
    have hh := Nat.pow_le_pow_left (show 4*40-5*t ≤ 55 by omega) 2
    omega
  · intro h
    have hh := Nat.pow_le_pow_left (show 60 ≤ 4*40-5*t by omega) 2
    omega

def Screen40 (f : Policy) (K : ℕ) : Prop :=
  ∀ t ≤ 200, honest f 200 K t = true → 52*(40+t)+90 ≤ (4*40-5*t)^2

theorem minimum171 (f : Policy) (K : ℕ) (guard : Protect f 200 K)
    (screen : Screen40 f K) (exists_pass : NonemptyCredit f 200 K) : 171 ≤ K := by
  have h := necessary f 200 K 20 guard
    (fun t hl ht => (cutoff40 t).mp (screen t hl ht)) exists_pass
  omega

theorem boundary174 (f : Policy) (K : ℕ) (limit : TwoLimit f 200 K 20)
    (pass : honest f 200 K 20 = true) : 174 ≤ K := by
  have h := two_obstruction f 200 K 20 limit pass
  by_contra hbad
  have hh := Nat.choose_le_choose 2 (show 7 ≤ 200-20-K by omega)
  rw [Nat.choose_two_right, Nat.choose_two_right] at h
  rw [Nat.choose_two_right, Nat.choose_two_right] at hh
  omega

theorem minimum172 (f : Policy) (K : ℕ) (guard : Protect f 200 K)
    (screen : Screen40 f K) (limit : TwoLimit f 200 K 20)
    (exists_pass : NonemptyCredit f 200 K) : 172 ≤ K := by
  obtain ⟨t,hl,ht,hk⟩ := last_credit f 200 K guard exists_pass
  have := (cutoff40 t).mp (screen t hl ht)
  by_cases h : t = 20
  · subst t
    have := boundary174 f K limit ht
    omega
  · omega

#print axioms hidden_tail
#print axioms last_credit
#print axioms necessary
#print axioms two_obstruction
#print axioms cutoff40
#print axioms minimum171
#print axioms boundary174
#print axioms minimum172
end TQM.Refusal
