import Windows

/-!
# From literal moving sums to the exclusion process

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Enumerate all words of a given length. Each letter 0, 1, m+2 is counted
with its multiplicity 1, 9, 10 among twenty equiprobable die faces.
The literal test on every window and the small state recursion give
the same count at every length containing at least one full window.
-/
namespace EqualProcess
open State

def faces (m : Nat) : Nat → (List Nat → Bool) → Nat
  | 0, test => if test [] then 1 else 0
  | n+1, test =>
      faces m n (fun xs => test (0 :: xs)) +
      9 * faces m n (fun xs => test (1 :: xs)) +
      10 * faces m n (fun xs => test ((m+2) :: xs))

/-- Surviving face strings of length n tested by the actual moving sums. -/
def literal (m n : Nat) := faces m n (fun xs => decide (windows m xs))

theorem faces_congr (m n : Nat) (f g : List Nat → Bool)
    (agree : ∀ xs : List Nat, xs.length = n →
      (∀ a ∈ xs, a = 0 ∨ a = 1 ∨ a = m+2) → f xs = g xs) :
    faces m n f = faces m n g := by
  induction n generalizing f g with
  | zero => rw [faces, faces, agree [] rfl (by simp)]
  | succ n ih =>
    have each (a : Nat) (ha : a = 0 ∨ a = 1 ∨ a = m+2) :
        faces m n (fun xs => f (a::xs)) = faces m n (fun xs => g (a::xs)) := by
      apply ih
      intro xs hlen hx
      exact agree (a::xs) (by simp [hlen]) (List.forall_mem_cons.mpr ⟨ha, hx⟩)
    rw [faces, faces, each 0 (by simp), each 1 (by simp), each (m+2) (by simp)]

private theorem none_pass (m n : Nat) : faces m n (fun _ => false) = 0 := by
  induction n <;> simp_all [faces]

/-- Restrictions imposed on the beginning of the remaining word by
the most recent nonzero label. After an ordinary one, exclude highs.
After a high, require zeros. -/
def restriction (m : Nat) : State → List Nat → Prop
  | free, _ => True
  | ordinary b, xs => ∀ y ∈ xs.take (b+1), y ≠ m+2
  | forced b, xs => ∀ y ∈ xs.take (b+1), y = 0

private theorem reg_spec (m b : Nat) (xs : List Nat) :
    restriction m (reg b) xs ↔ ∀ y ∈ xs.take b, y ≠ m+2 := by
  cases b <;> simp [reg, restriction]

private theorem ban_spec (m b : Nat) (xs : List Nat) :
    restriction m (ban b) xs ↔ ∀ y ∈ xs.take b, y = 0 := by
  cases b <;> simp [ban, restriction]

instance (m : Nat) (s : State) (xs : List Nat) : Decidable (restriction m s xs) := by
  cases s <;> unfold restriction <;> infer_instance

def accepts (m : Nat) (s : State) (xs : List Nat) : Bool :=
  decide (valid m xs ∧ restriction m s xs)

private theorem zero_valid (m : Nat) (xs : List Nat) :
    valid m (0 :: xs) ↔ valid m xs := by
  rw [valid_cons]
  simp

private theorem one_valid (m : Nat) (xs : List Nat) :
    valid m (1 :: xs) ↔ valid m xs ∧ restriction m (reg m) xs := by
  rw [valid_cons, reg_spec]
  simp [show 1 ≠ m+2 by omega]

private theorem high_valid (m : Nat) (xs : List Nat) :
    valid m ((m+2) :: xs) ↔ valid m xs ∧ restriction m (ban m) xs := by
  rw [valid_cons, ban_spec]
  refine and_congr_right fun _ => ⟨fun h y hy => (h y hy).1 rfl, ?_⟩
  intro h y hy
  simp [h y hy]

private theorem from_free (m : Nat) :
    (fun xs => accepts m free (0 :: xs)) = accepts m free ∧
    (fun xs => accepts m free (1 :: xs)) = accepts m (reg m) ∧
    (fun xs => accepts m free ((m+2) :: xs)) = accepts m (ban m) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext xs <;> rw [Bool.eq_iff_iff] <;>
    simp [accepts, zero_valid, one_valid, high_valid, restriction]

private theorem from_ordinary (m b : Nat) (hb : b ≤ m) :
    (fun xs => accepts m (ordinary b) (0 :: xs)) = accepts m (reg b) ∧
    (fun xs => accepts m (ordinary b) (1 :: xs)) = accepts m (reg m) ∧
    (fun xs => accepts m (ordinary b) ((m+2) :: xs)) = (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext xs <;> rw [Bool.eq_iff_iff] <;>
    simp [accepts, zero_valid, one_valid, restriction.eq_2, reg_spec,
      show 1 ≠ m+2 by omega]
  exact fun _ h y hy => h y (List.take_subset_take_left xs hb hy)

private theorem from_forced (m b : Nat) :
    (fun xs => accepts m (forced b) (0 :: xs)) = accepts m (ban b) ∧
    (fun xs => accepts m (forced b) (1 :: xs)) = (fun _ => false) ∧
    (fun xs => accepts m (forced b) ((m+2) :: xs)) = (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext xs <;> rw [Bool.eq_iff_iff] <;>
    simp [accepts, zero_valid, restriction.eq_3, ban_spec]

/-- All states reached by the process remember at most m positions. -/
def remaining : State → Nat
  | free => 0
  | ordinary b | forced b => b+1

private theorem reg_remaining (b : Nat) : remaining (reg b) = b := by
  cases b <;> rfl

private theorem ban_remaining (b : Nat) : remaining (ban b) = b := by
  cases b <;> rfl

theorem states_eq (m n : Nat) (s : State) (hs : remaining s ≤ m) :
    faces m n (accepts m s) = paths m n s := by
  induction n generalizing s with
  | zero => cases s <;> simp [faces, paths, accepts, restriction]
  | succ n ih =>
    cases s with
    | free =>
      obtain ⟨hz, ho, hh⟩ := from_free m
      rw [faces, hz, ho, hh, ih free hs, ih (reg m) (by simp [reg_remaining]),
        ih (ban m) (by simp [ban_remaining]), paths]
    | ordinary b =>
      change b+1 ≤ m at hs
      obtain ⟨hz, ho, hh⟩ := from_ordinary m b (by omega)
      rw [faces, hz, ho, hh, none_pass, ih (reg b) (by rw [reg_remaining]; omega),
        ih (reg m) (by simp [reg_remaining]), paths]
      simp
    | forced b =>
      change b+1 ≤ m at hs
      obtain ⟨hz, ho, hh⟩ := from_forced m b
      rw [faces, hz, ho, hh, none_pass, ih (ban b) (by rw [ban_remaining]; omega), paths]
      simp

theorem literal_eq (m n : Nat) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    literal m n = q m n := by
  unfold literal q
  rw [← states_eq m n free (Nat.zero_le _)]
  apply faces_congr
  intro xs hlen hx
  rw [Bool.eq_iff_iff]
  simp [accepts, restriction, windows_iff m xs hm (by omega) hx]

#print axioms states_eq
#print axioms literal_eq
end EqualProcess
