import Words
import Loss

/-! # Reading a discrete history from newest to oldest
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/
namespace EqualProcess

open State

def alphabet (m : Nat) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, x = 0 ∨ x = 1 ∨ x = m+2

def memState (m : Nat) : Nat → List Nat → State
  | 0, _ => free
  | _+1, [] => free
  | b+1, x::xs =>
    if x = 0 then memState m b xs else if x = 1 then reg (b+1) else ban (b+1)

def decay : State → State
  | free => free
  | ordinary n => reg n
  | forced n => ban n

theorem state_decay (m b : Nat) (xs : List Nat) :
    memState m b xs = decay (memState m (b+1) xs) := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [memState]
      split <;> try rfl
      split <;> rfl
  | succ b ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [memState]
      split
      · exact ih xs
      · split <;> rfl

theorem state_sum (m b : Nat) (xs : List Nat) (hb : b ≤ m)
    (ha : alphabet m xs) (h : (xs.take b).sum ≤ m+2) :
    match memState m b xs with
    | free => (xs.take b).sum = 0
    | ordinary n => n < b ∧ 0 < (xs.take b).sum ∧ (xs.take b).sum ≤ b
    | forced n => n < b ∧ (xs.take b).sum = m+2 := by
  induction b generalizing xs with
  | zero => simp [memState]
  | succ b ih =>
    cases xs with
    | nil => simp [memState]
    | cons x xs =>
      have ax := ha x (by simp)
      have sub : alphabet m xs := fun y hy => ha y (List.mem_cons_of_mem _ hy)
      simp only [List.take_succ_cons, List.sum_cons] at h ⊢
      have old := ih xs (by omega) sub (by omega)
      rcases ax with rfl | rfl | rfl
      · simp only [memState, if_true]
        cases hx : memState m b xs <;> rw [hx] at old <;> omega
      · simp only [memState, show ¬ 1 = 0 by decide, if_false, if_true, reg]
        cases hx : memState m b xs <;> rw [hx] at old <;> omega
      · simp [memState, ban]; omega

def ok (m a : Nat) (xs : List Nat) : Prop :=
  m ≤ xs.length → a + (xs.take m).sum ≤ m+2

instance (m a : Nat) (xs : List Nat) : Decidable (ok m a xs) := by
  unfold ok
  infer_instance

def follow (m : Nat) : Nat → List Nat → Nat
  | 0, _ => 1
  | n+1, xs =>
    (if ok m 0 xs then follow m n (0::xs) else 0) +
    9 * (if ok m 1 xs then follow m n (1::xs) else 0) +
    10 * (if ok m (m+2) xs then follow m n ((m+2)::xs) else 0)

private theorem shrink_sum (m : Nat) (xs : List Nat) :
    (xs.take m).sum ≤ (xs.take (m+1)).sum := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp
    | cons a xs => simp only [List.take_succ_cons, List.sum_cons]; exact Nat.add_le_add_left (ih xs) a

/-- A short initial word containing a forbidden pair cannot pass its first
full window. The number of future steps here includes that window. -/
theorem invalid (m n : Nat) (xs : List Nat) (hn : 0 < n) (hl : m+1 ≤ xs.length+n)
    (h : m+2 < (xs.take m).sum) : follow m n xs = 0 := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have each (a : Nat) : (if ok m a xs then follow m n (a::xs) else 0) = 0 := by
      split
      next he =>
        unfold ok at he
        have lt : xs.length < m := by omega
        have small : (xs.take m) = xs := List.take_of_length_le (by omega)
        rw [small] at h
        apply ih _ (by omega) (by simp only [List.length_cons]; omega)
        rw [List.take_of_length_le (by simp only [List.length_cons]; omega), List.sum_cons]
        omega
      · rfl
    rw [follow, each, each, each]

theorem follow_eq (m n : Nat) (xs : List Nat) (hm : 2 ≤ m)
    (hl : m+1 ≤ xs.length+n) (ha : alphabet m xs) (hv : (xs.take m).sum ≤ m+2) :
    follow m n xs = paths m n (memState m m xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have each (a : Nat) (aa : a=0 ∨ a=1 ∨ a=m+2) :
        (if ok m a xs then follow m n (a::xs) else 0) =
        (if a+(xs.take m).sum ≤ m+2 then paths m n (memState m m (a::xs)) else 0) := by
      by_cases hh : a+(xs.take m).sum ≤ m+2
      · rw [if_pos hh, if_pos (show ok m a xs from fun _ => hh)]
        apply ih
        · simp only [List.length_cons]; omega
        · exact List.forall_mem_cons.mpr ⟨aa,ha⟩
        · have := shrink_sum m (a::xs)
          rw [List.take_succ_cons, List.sum_cons] at this
          omega
      · rw [if_neg hh]
        split
        next hx =>
          unfold ok at hx
          have lt : xs.length < m := by omega
          apply invalid _ _ _ (by omega) (by simp only [List.length_cons]; omega)
          rw [List.take_of_length_le (by simp only [List.length_cons]; omega), List.sum_cons]
          rw [List.take_of_length_le (by omega : xs.length ≤ m)] at hh
          omega
        · rfl
    have z : memState m m (0::xs) = decay (memState m m xs) := by
      cases m with
      | zero => omega
      | succ m => exact state_decay (m+1) m xs
    have one : memState m m (1::xs) = reg m := by cases m <;> simp [memState, reg]
    have high : memState m m ((m+2)::xs) = ban m := by cases m <;> simp [memState, ban]
    rw [follow, each 0 (by simp), each 1 (by simp), each (m+2) (by simp), z, one, high]
    have prev := state_sum m m xs (Nat.le_refl _) ha hv
    cases eq : memState m m xs <;> rw [eq] at prev <;> simp only [paths, decay] <;>
      (repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> omega

theorem start_count (m n : Nat) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    follow m n [] = q m n := by
  rw [follow_eq m n [] hm (by simpa) (by simp [alphabet]) (by simp)]
  cases m <;> rfl

theorem memory_bound (m n : Nat) (xs : List Nat) (hm : 2 ≤ m)
    (hn : 3*m+1 ≤ n) (ha : alphabet m xs) :
    10 * (10^(2*m) * follow m n xs) ≤
      10^(2*m) * follow m (n+1) xs + 290 * (tri m * follow m n xs) := by
  by_cases hv : (xs.take m).sum ≤ m+2
  · rw [follow_eq m n xs hm (by omega) ha hv, follow_eq m (n+1) xs hm (by omega) ha hv]
    have prev := state_sum m m xs (Nat.le_refl _) ha hv
    cases eq : memState m m xs with
    | free => exact (suffix m n 0 hm hn (by omega)).1.2
    | ordinary b =>
      rw [eq] at prev
      exact (suffix m n (b+1) hm hn (by omega)).1.2
    | forced b =>
      rw [eq] at prev
      exact (suffix m n (b+1) hm hn (by omega)).2.2
  · rw [invalid m n xs (by omega) (by omega) (by omega)]
    simp

#print axioms start_count
#print axioms memory_bound
end EqualProcess
