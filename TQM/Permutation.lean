import Clean
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# From uniform permutations of identities to uniform binary audit words

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Permuting the positions of an unlabelled word is enough to map any word
with h misses to any other word with the same number of misses. Composition
with that position permutation is a bijection on the original identity
orders. Thus every word is realized by the same positive number of orders.
-/

namespace TQM.Permutation

variable {m h : ℕ}

/-- The probability under a uniformly random permutation of distinct record IDs. -/
noncomputable def prob (labels : Fin m → Bool) (rule : List Bool → Bool) : ℝ :=
  ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
    rule (List.ofFn (labels ∘ σ)) = true)).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ)

private theorem total_count (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [List.count_cons] <;> omega

private theorem count_card (f : Fin m → Bool) (b : Bool) :
    (List.ofFn f).count b = Fintype.card {i // f i = b} := by
  simp only [Fintype.card_subtype, Finset.card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons, ih]
    cases b <;> cases hb : f 0 <;> simp [Nat.add_comm]

private theorem word_equiv (f : Fin m → Bool) (w : List Bool)
    (hl : w.length = m) (hc : w.count true = (List.ofFn f).count true) :
    ∃ e : Equiv.Perm (Fin m), List.ofFn (f ∘ e) = w := by
  subst m
  let g := w.get
  have hg : List.ofFn g = w := List.ofFn_get w
  have hcard (b : Bool) :
      Fintype.card {i // g i = b} = Fintype.card {i // f i = b} := by
    rw [← count_card, ← count_card, hg]
    cases b
    · have hw := total_count w
      have hf := total_count (List.ofFn f)
      rw [List.length_ofFn] at hf
      omega
    · exact hc
  let φ := fun b => Fintype.equivOfCardEq (hcard b)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv f))
  have he : f ∘ e = g := by
    funext i
    exact (φ (g i) ⟨i,rfl⟩).property
  exact ⟨e, he ▸ hg⟩

private def reindex (e : Equiv.Perm (Fin m)) : Equiv.Perm (Equiv.Perm (Fin m)) where
  toFun σ := e.trans σ
  invFun σ := e.symm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

private def orders (f : Fin m → Bool) (w : List Bool) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin m) => List.ofFn (f ∘ σ) = w

theorem fiber_eq (f : Fin m → Bool) (w : List Bool)
    (hl : w.length = m) (hc : w.count true = (List.ofFn f).count true) :
    (orders f w).card = (orders f (List.ofFn f)).card := by
  obtain ⟨e, rfl⟩ := word_equiv f w hl hc
  symm
  apply Finset.card_equiv (reindex e)
  intro σ
  simp only [orders, Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_inj]
  constructor
  · intro h
    exact congrArg (fun g : Fin m → Bool => g ∘ e) h
  · intro h
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun h j

private theorem count_orders (f : Fin m → Bool) (hh : (List.ofFn f).count true = h)
    (t : Finset (List Bool)) (ht : t ⊆ Clean.words m h) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => List.ofFn (f ∘ σ) ∈ t)).card =
      t.card * (orders f (List.ofFn f)).card := by
  let fibers := fun σ : Equiv.Perm (Fin m) => List.ofFn (f ∘ σ)
  let s := Finset.univ.filter fun σ => fibers σ ∈ t
  have hm : Set.MapsTo fibers (s : Set (Equiv.Perm (Fin m))) (t : Set (List Bool)) :=
    fun _ hσ => (Finset.mem_filter.mp hσ).2
  change s.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _w ∈ t, (orders f (List.ofFn f)).card := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨hl, hc⟩ := (Clean.mem_words _ _ _).mp (ht hw)
      rw [← fiber_eq f w hl (hc.trans hh.symm)]
      congr 1
      ext σ
      simp only [s, fibers, orders, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right_of_imp fun he => he.symm ▸ hw
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- Uniform permutations of record IDs induce exactly the uniform distribution
on binary words of the given length and number of marked records. -/
theorem uniform (labels : Fin m → Bool) (hh : (List.ofFn labels).count true = h)
    (rule : List Bool → Bool) :
    prob labels rule = ((Clean.accepted m h rule).card : ℝ) / (m.choose h : ℝ) := by
  have mem (σ : Equiv.Perm (Fin m)) :
      List.ofFn (labels ∘ σ) ∈ Clean.words m h := by
    rw [Clean.mem_words, List.length_ofFn, (σ.ofFn_comp_perm labels).count_eq, hh]
    exact ⟨rfl,rfl⟩
  have hall := count_orders labels hh _ (Finset.Subset.refl (Clean.words m h))
  have hgood := count_orders labels hh (Clean.accepted m h rule) (Finset.filter_subset _ _)
  have hmem : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      List.ofFn (labels ∘ σ) ∈ Clean.words m h)) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, mem, and_self]
  rw [hmem, Finset.card_univ, Clean.card_words] at hall
  simp only [Clean.accepted, Finset.mem_filter, mem, true_and] at hgood
  have hpos : 0 < (orders labels (List.ofFn labels)).card := by
    apply Finset.card_pos.mpr
    exact ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  unfold prob Clean.accepted
  rw [hall, hgood, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast hpos.ne')]

#print axioms fiber_eq
#print axioms uniform
end TQM.Permutation
