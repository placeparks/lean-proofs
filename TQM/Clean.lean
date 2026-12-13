import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Count

/-!
# Earliest all-clean certification under local count budgets

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

A word records an entire binary audit order, with true for a missed defect.
A deterministic rule that certifies on a clean prefix certifies every
completion of that prefix. The budget at H is the maximum allowed number
of certifying words with H missed defects, after any rounding down.
-/

namespace TQM
namespace Clean

private def push (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := by intro x y h; exact (List.cons.inj h).2

def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | m+1, 0 => (words m 0).map (push false)
  | m+1, h+1 => (words m h).map (push true) ∪ (words m (h+1)).map (push false)

theorem mem_words (m h : ℕ) (w : List Bool) :
    w ∈ words m h ↔ w.length = m ∧ w.count true = h := by
  induction m generalizing h w with
  | zero => cases w <;> cases h <;> simp [words]
  | succ m ih =>
    cases w with
    | nil => cases h <;> simp [words, push]
    | cons b s => cases b <;> cases h <;> simp [words, push, ih, List.count_cons]

theorem card_words (m h : ℕ) : (words m h).card = m.choose h := by
  induction m generalizing h with
  | zero => cases h <;> simp [words]
  | succ m ih =>
    cases h with
    | zero => simp [words, ih]
    | succ h =>
      have hd : Disjoint ((words m h).map (push true))
          ((words m (h+1)).map (push false)) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨y, _, he⟩ := Finset.mem_map.mp hw'
        simp [push] at he
      rw [words, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map,
        ih, ih, Nat.choose_succ_succ]

private def prefixZeros (n : ℕ) : List Bool ↪ List Bool where
  toFun w := List.replicate n false ++ w
  inj' := by intro x y h; exact List.append_cancel_left h

def clean (n : ℕ) (w : List Bool) := decide (w.take n = List.replicate n false)

def accepted (m h : ℕ) (rule : List Bool → Bool) :=
  (words m h).filter (fun w => rule w = true)

theorem clean_count (m h n : ℕ) (hn : n ≤ m) :
    (accepted m h (clean n)).card = (m-n).choose h := by
  have eq : accepted m h (clean n) = (words (m-n) h).map (prefixZeros n) := by
    ext w
    simp only [accepted, Finset.mem_filter, mem_words, clean, decide_eq_true_eq,
      Finset.mem_map, prefixZeros, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hl, hc⟩, hw⟩
      have hcat : List.replicate n false ++ w.drop n = w := by
        rw [← hw, List.take_append_drop]
      refine ⟨w.drop n, ⟨by simp [hl], ?_⟩, hcat⟩
      have hh := congrArg (List.count true) hcat
      simpa [List.count_append, List.count_replicate, hc] using hh
    · rintro ⟨x, ⟨hl, hc⟩, rfl⟩
      refine ⟨⟨by simp [hl, Nat.add_sub_of_le hn], ?_⟩, ?_⟩
      · simp [List.count_append, List.count_replicate, hc]
      · rw [List.take_append_of_le_length (by simp)]
        simp
  rw [eq, Finset.card_map, card_words]

def feasible (m n : ℕ) (budget : ℕ → ℕ) : Prop :=
  ∃ rule : List Bool → Bool,
    (∀ w, w.length = m → clean n w = true → rule w = true) ∧
    ∀ h ≤ m, (accepted m h rule).card ≤ budget h

/-- Sharp for deterministic binary decisions under each given local budget.
Sufficiency uses the rule that checks just the first n audited units. -/
theorem feasible_iff (m n : ℕ) (budget : ℕ → ℕ) (hn : n ≤ m) :
    feasible m n budget ↔ ∀ h ≤ m, (m-n).choose h ≤ budget h := by
  constructor
  · rintro ⟨rule, hclean, hb⟩ h hh
    rw [← clean_count m h n hn]
    apply le_trans _ (hb h hh)
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hm, hclean w ((mem_words m h w).mp hm).1 hc⟩
  · intro hb
    refine ⟨clean n, fun _ _ h => h, fun h hh => ?_⟩
    rw [clean_count m h n hn]
    exact hb h hh

/-- When every order is allowed up through J misses and none thereafter,
exactly m-J clean inspections are necessary and sufficient at minimum. -/
theorem strict_guard (m n J : ℕ) (hn : n ≤ m) :
    feasible m n (fun h => if h ≤ J then m.choose h else 0) ↔ m-J ≤ n := by
  rw [feasible_iff _ _ _ hn]
  constructor
  · intro hb
    by_contra! h
    have hc := hb (m-n) (by omega)
    rw [if_neg (by omega), Nat.choose_self] at hc
    omega
  · intro h j hj
    split
    · exact Nat.choose_le_choose j (Nat.sub_le _ _)
    · rw [Nat.choose_eq_zero_of_lt (by omega : m-n < j)]

#print axioms mem_words
#print axioms card_words
#print axioms clean_count
#print axioms feasible_iff
#print axioms strict_guard
end Clean
end TQM
