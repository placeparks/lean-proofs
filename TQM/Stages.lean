import Clean
import Mathlib.Data.Finset.Basic

/-!
# Exact count of all audit paths meeting a multistage rule

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The j-th schedule entry, indexed from zero, is a look at which at most
j missed defects are allowed. The dynamic program counts each word
only once even if that word would meet several stages. The statements
also cover an empty schedule, repeated looks, and a look at time zero.
-/

namespace TQM.Stages
open TQM.Clean

def hit (steps : List ℕ) (w : List Bool) : Bool :=
  (List.range steps.length).any fun j =>
    match steps[j]? with
    | none => false
    | some n => decide (n ≤ w.length ∧ (w.take n).count true ≤ j)

theorem hit_iff (steps : List ℕ) (w : List Bool) :
    hit steps w = true ↔ ∃ j n : ℕ, steps[j]? = some n ∧
      n ≤ w.length ∧ (w.take n).count true ≤ j := by
  rw [hit, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    cases e : steps[j]? with
    | none => simp [e] at hj
    | some n => exact ⟨j, n, e, by simpa [e] using hj⟩
  · rintro ⟨j, n, e, hn⟩
    have hj := (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨j, List.mem_range.mpr hj, by simpa [e] using hn⟩

def atLook (steps : List ℕ) (m h : ℕ) : Bool :=
  (List.range steps.length).any fun j => decide (steps[j]? = some m ∧ h ≤ j)

theorem atLook_iff (steps : List ℕ) (m h : ℕ) :
    atLook steps m h = true ↔ ∃ j, steps[j]? = some m ∧ h ≤ j := by
  simp only [atLook, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, t⟩
    exact ⟨j, t⟩
  · rintro ⟨j, e, hi⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp e).choose, e, hi⟩

private theorem hit_last (steps : List ℕ) (w : List Bool)
    (h : atLook steps w.length (w.count true) = true) :
    hit steps w = true := by
  obtain ⟨j,e,hj⟩ := (atLook_iff ..).mp h
  apply (hit_iff ..).mpr
  exact ⟨j, w.length, e, le_rfl, by simpa using hj⟩

theorem hit_append (steps : List ℕ) (w : List Bool) (b : Bool) :
    hit steps (w ++ [b]) = true ↔
      hit steps w = true ∨ atLook steps (w.length+1) ((w ++ [b]).count true) = true := by
  constructor
  · intro h
    obtain ⟨j,n,e,hn,hj⟩ := (hit_iff ..).mp h
    simp only [List.length_append, List.length_singleton] at hn
    by_cases h' : n ≤ w.length
    · rw [List.take_append_of_le_length h'] at hj
      exact .inl ((hit_iff ..).mpr ⟨j,n,e,h',hj⟩)
    · have he : n = w.length + 1 := by omega
      subst n
      rw [List.take_of_length_le (by simp)] at hj
      exact .inr ((atLook_iff ..).mpr ⟨j,e,hj⟩)
  · rintro (h|h)
    · obtain ⟨j,n,e,hn,hj⟩ := (hit_iff ..).mp h
      apply (hit_iff ..).mpr
      exact ⟨j,n,e,by simp; omega, by rw [List.take_append_of_le_length hn]; exact hj⟩
    · exact hit_last _ _ (by simpa only [List.length_append, List.length_singleton] using h)

private def snoc (b : Bool) : List Bool ↪ List Bool where
  toFun w := w ++ [b]
  inj' := fun _ _ h => List.append_cancel_right h

private theorem snoc_eq (w x : List Bool) (b d : Bool) :
    w ++ [b] = x ++ [d] ↔ b=d ∧ w=x := by
  constructor
  · intro h
    simpa using congrArg List.reverse h
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem acceptance (steps : List ℕ) (m h : ℕ) (w : List Bool) :
    w ∈ accepted m h (hit steps) ↔ w.length = m ∧ w.count true = h ∧ hit steps w = true := by
  simp [accepted, mem_words, and_assoc]

private theorem mem_snoc (steps : List ℕ) (m h : ℕ) (w : List Bool) (b d : Bool) :
    w ++ [b] ∈ (accepted m h (hit steps)).map (snoc d) ↔
      d = b ∧ w ∈ accepted m h (hit steps) := by
  rw [Finset.mem_map]
  simp only [snoc, Function.Embedding.coeFn_mk, snoc_eq]
  constructor
  · rintro ⟨x,hx,e,rfl⟩
    exact ⟨e,hx⟩
  · rintro ⟨e,hx⟩
    exact ⟨w,hx,e,rfl⟩

private theorem no_look (steps : List ℕ) (m h : ℕ) (w : List Bool) (b : Bool)
    (hl : atLook steps (m+1) h ≠ true) :
    w ++ [b] ∈ accepted (m+1) h (hit steps) ↔
      w.length = m ∧ (w ++ [b]).count true = h ∧ hit steps w = true := by
  rw [acceptance, hit_append]
  simp only [List.length_append, List.length_singleton, Nat.add_left_inj]
  constructor
  · rintro ⟨e, k, ha|hb⟩
    · exact ⟨e,k,ha⟩
    · rw [e,k] at hb
      contradiction
  · rintro ⟨e,k,ha⟩
    exact ⟨e,k,Or.inl ha⟩

theorem accept_succ (steps : List ℕ) (m h : ℕ) :
    (accepted (m+1) h (hit steps)).card =
      if atLook steps (m+1) h then (m+1).choose h
      else (accepted m h (hit steps)).card +
        (if h = 0 then 0 else (accepted m (h-1) (hit steps)).card) := by
  split
  next hl =>
    have hs : accepted (m+1) h (hit steps) = words (m+1) h := by
      ext w
      simp only [accepted, Finset.mem_filter, and_iff_left_iff_imp]
      intro hw
      obtain ⟨e,k⟩ := (mem_words ..).mp hw
      apply hit_last
      rw [e,k]
      exact hl
    rw [hs,card_words]
  next hl =>
    cases h with
    | zero =>
      have hs : accepted (m+1) 0 (hit steps) = (accepted m 0 (hit steps)).map (snoc false) := by
        ext w
        induction w using List.reverseRecOn with
        | nil => simp [acceptance, snoc]
        | append_singleton w b _ =>
          rw [no_look _ _ _ _ _ hl, mem_snoc, acceptance]
          cases b <;> simp [List.count_append]
      simp [hs]
    | succ h =>
      have hs : accepted (m+1) (h+1) (hit steps) =
          (accepted m (h+1) (hit steps)).map (snoc false) ∪
          (accepted m h (hit steps)).map (snoc true) := by
        ext w
        induction w using List.reverseRecOn with
        | nil => simp [acceptance, snoc]
        | append_singleton w b _ =>
          rw [no_look _ _ _ _ _ hl, Finset.mem_union, mem_snoc, mem_snoc, acceptance, acceptance]
          cases b <;> simp [List.count_append]
      have hd : Disjoint ((accepted m (h+1) (hit steps)).map (snoc false))
          ((accepted m h (hit steps)).map (snoc true)) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨y, _, he⟩ := Finset.mem_map.mp hw'
        simp [snoc, snoc_eq] at he
      rw [hs, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
      simp

/-- A factorial expression avoids expanding the whole Pascal recursion
during computation of a cap at a scheduled look. -/
def binom (m h : ℕ) := if h ≤ m then m.factorial / (h.factorial * (m-h).factorial) else 0

theorem binom_eq (m h : ℕ) : binom m h = m.choose h := by
  unfold binom
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

/-- Each row represents accepted counts for all possible hidden totals
at the given prefix length. Arguments outside the previous row count as zero. -/
def counts (steps : List ℕ) : ℕ → Array ℕ
  | 0 => #[if atLook steps 0 0 then 1 else 0]
  | m+1 =>
    let previous := counts steps m
    Array.ofFn fun i : Fin (m+2) =>
      let h := i.val
      if atLook steps (m+1) h then binom (m+1) h
      else (previous[h]?).getD 0 + (if h = 0 then 0 else (previous[h-1]?).getD 0)

def count (steps : List ℕ) (m h : ℕ) := ((counts steps m)[h]?).getD 0

theorem size_counts (steps : List ℕ) (m : ℕ) : (counts steps m).size = m+1 := by
  cases m <;> simp [counts]

theorem count_correct (steps : List ℕ) (m h : ℕ) :
    count steps m h = (accepted m h (hit steps)).card := by
  induction m generalizing h with
  | zero =>
    cases h with
    | zero =>
      have h0 : hit steps [] = true ↔ atLook steps 0 0 = true := by
        rw [hit_iff, atLook_iff]
        simp
      by_cases hp : atLook steps 0 0 = true <;>
        simp [count, counts, accepted, words, Finset.filter_singleton, h0, hp]
    | succ h => simp [count, counts, accepted, words]
  | succ m ih =>
    by_cases hh : h ≤ m+1
    · rw [accept_succ, ← ih, ← ih]
      unfold count
      rw [counts, Array.getElem?_ofFn, dif_pos (by omega : h < m+2)]
      simp only [Option.getD_some, binom_eq]
    · have hempty : accepted (m+1) h (hit steps) = ∅ := by
        apply Finset.eq_empty_of_forall_not_mem
        intro w hw
        have hm := (acceptance ..).mp hw
        have : w.count true ≤ w.length := List.count_le_length
        omega
      unfold count
      rw [hempty, Array.getElem?_eq_none (by rw [size_counts]; omega)]
      rfl

theorem counts_correct (steps : List ℕ) (m h : ℕ) (hh : h ≤ m) :
    (counts steps m)[h]? = some (accepted m h (hit steps)).card := by
  rw [← count_correct]
  unfold count
  rw [Array.getElem?_eq_getElem (by rw [size_counts]; omega)]
  rfl

/-- A single dynamic pass checks *all* possible hidden totals. The
entry for each total is an integer upper bound on accepted orders. -/
def fits (steps : List ℕ) (m : ℕ) (budget : ℕ → ℕ) : Bool :=
  let row := counts steps m
  (List.range (m+1)).all fun h => decide ((row[h]?).getD 0 ≤ budget h)

theorem fits_iff (steps : List ℕ) (m : ℕ) (budget : ℕ → ℕ) :
    fits steps m budget = true ↔
    ∀ h ≤ m, (accepted m h (hit steps)).card ≤ budget h := by
  simp only [fits, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
  change (∀ h ≤ m, count steps m h ≤ budget h) ↔ _
  simp only [count_correct]

theorem fits_nil (m : ℕ) (budget : ℕ → ℕ) : fits [] m budget = true := by
  rw [fits_iff]
  intro h _
  simp [accepted, hit]

#print axioms hit_iff
#print axioms accept_succ
#print axioms counts_correct
#print axioms count_correct
#print axioms fits_iff
end TQM.Stages
