import Process

/-!
# Literal windows and pair exclusion

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The word stores labels. At span m + 1 the sum threshold is m + 2.5, so
passing is the integer comparison with m + 2. For short words there are
no windows, and the stronger pair exclusion need not be equivalent.
-/

namespace EqualProcess

def windows (m : Nat) (xs : List Nat) : Prop :=
  ∀ i ∈ List.range (xs.length - m), ((xs.drop i).take (m+1)).sum ≤ m+2

instance (m : Nat) (xs : List Nat) : Decidable (windows m xs) := by
  unfold windows
  infer_instance

def valid (m : Nat) (xs : List Nat) : Prop :=
  ∀ (i j : Nat) (hij : i < j) (hj : j < xs.length), j ≤ i+m →
    (xs[i]'(Nat.lt_trans hij hj) = m+2 → xs[j] = 0) ∧
    (xs[j] = m+2 → xs[i]'(Nat.lt_trans hij hj) = 0)

@[simp] theorem valid_nil (m : Nat) : valid m [] := by
  intro i j hij hj
  simp at hj

theorem valid_cons (m a : Nat) (xs : List Nat) :
    valid m (a::xs) ↔ valid m xs ∧
      ∀ y ∈ xs.take m, (a = m+2 → y = 0) ∧ (y = m+2 → a = 0) := by
  constructor
  · intro h
    constructor
    · intro i j hij hj hd
      have p := h (i+1) (j+1) (by omega) (by simp [hj]) (by omega)
      simpa only [List.getElem_cons_succ] using p
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_take]
      simp only [List.length_take] at hj
      have p := h 0 (j+1) (by omega) (by simp only [List.length_cons]; omega) (by omega)
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using p
  · rintro ⟨tail, head⟩ i j hij hj hd
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have hn : j < (xs.take m).length := by
          simp only [List.length_cons] at hj
          simp only [List.length_take]
          omega
        have p := head _ (List.getElem_mem hn)
        simpa only [List.getElem_take, List.getElem_cons_zero, List.getElem_cons_succ] using p
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact tail i j (by omega) (by simp only [List.length_cons] at hj; omega) (by omega)

instance instValid (m : Nat) : (xs : List Nat) → Decidable (valid m xs)
  | [] => isTrue (valid_nil m)
  | a :: xs =>
    letI := instValid m xs
    decidable_of_iff _ (valid_cons m a xs).symm

theorem valid_take {m : Nat} {xs : List Nat} (v : valid m xs) (k : Nat) :
    valid m (xs.take k) := by
  intro i j hij hj hd
  simp only [List.getElem_take]
  exact v i j hij (by simp only [List.length_take] at hj; omega) hd

private theorem member_bound (xs : List Nat) (a : Nat) (ha : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at ha
  | cons b ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

private theorem small_bound (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a (by simp)
    omega

private theorem short_iff (m : Nat) (xs : List Nat) (hl : xs.length ≤ m+1)
    (hx : ∀ a ∈ xs, a = 0 ∨ a = 1 ∨ a = m+2) : xs.sum ≤ m+2 ↔ valid m xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons] at hl
    have hs : xs.length ≤ m := by omega
    have ht := ih (by omega) (fun x h => hx x (List.mem_cons_of_mem _ h))
    rw [List.sum_cons, valid_cons, List.take_of_length_le hs, ← ht]
    constructor
    · intro ha
      refine ⟨by omega, ?_⟩
      intro y hy
      have := member_bound xs y hy
      omega
    · rintro ⟨h, p⟩
      rcases hx a (by simp) with ha | ha | ha
      · omega
      · have s := small_bound xs 1 (by
          intro y hy
          have := hx y (List.mem_cons_of_mem _ hy)
          have := (p y hy).2
          omega)
        omega
      · have s := small_bound xs 0 (fun y hy => Nat.le_of_eq ((p y hy).1 ha))
        omega

private theorem windows_cons (m a : Nat) (xs : List Nat) (hl : m ≤ xs.length) :
    windows m (a::xs) ↔ ((a::xs).take (m+1)).sum ≤ m+2 ∧ windows m xs := by
  simp only [windows, List.mem_range, List.length_cons]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [List.drop_zero] using h 0 (by omega)
    · intro i hi
      simpa only [List.drop_succ_cons] using h (i+1) (by omega)
  · rintro ⟨head, tail⟩ (_ | i) hi
    · exact head
    · exact tail i (by omega)

/-- The paper uses m ≥ 2. The same reduction also works at smaller spans. -/
theorem windows_iff (m : Nat) (xs : List Nat) (_hm : 2 ≤ m) (hl : m+1 ≤ xs.length)
    (hx : ∀ a ∈ xs, a = 0 ∨ a = 1 ∨ a = m+2) : windows m xs ↔ valid m xs := by
  induction xs with
  | nil => simp at hl
  | cons a xs ih =>
    simp only [List.length_cons] at hl
    rw [windows_cons m a xs (by omega), short_iff m _ (by simp; omega)
      (fun x h => hx x (List.mem_of_mem_take h))]
    by_cases hs : m+1 ≤ xs.length
    · rw [ih hs (fun x h => hx x (List.mem_cons_of_mem _ h))]
      constructor
      · rintro ⟨head, tail⟩
        rw [List.take_succ_cons, valid_cons, List.take_take, Nat.min_self] at head
        exact (valid_cons m a xs).mpr ⟨tail, head.2⟩
      · intro v
        exact ⟨valid_take v _, ((valid_cons m a xs).mp v).1⟩
    · rw [List.take_of_length_le (by simp only [List.length_cons]; omega)]
      simp [windows, show xs.length - m = 0 by omega]

#print axioms valid_cons
#print axioms windows_iff

end EqualProcess
