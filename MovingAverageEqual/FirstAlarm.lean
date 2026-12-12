import Convergence

/-!
# Direct enumeration of the first alarm

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The numerator used for each summand of the first moment is exactly
the weighted count of strings passing every earlier window and
exceeding the sum limit at the final window.
-/
namespace EqualProcess

/-- A test that ignores the final die face counts twenty extensions
of each accepted word. The face recursion itself reads from the left. -/
theorem faces_dropLast (m n : Nat) (test : List Nat → Bool) :
    faces m (n+1) (fun xs => test xs.dropLast) = 20 * faces m n test := by
  induction n generalizing test with
  | zero =>
    simp only [faces, List.dropLast]
    omega
  | succ n ih =>
    have part (a : Nat) :
        faces m (n+1) (fun xs => test (a::xs).dropLast) =
          20 * faces m n (fun xs => test (a::xs)) := by
      rw [← ih (fun xs => test (a::xs))]
      apply faces_congr
      intro xs hl _
      rw [List.dropLast_cons_of_ne_nil (List.length_pos_iff.mp (by omega))]
    rw [faces, part 0, part 1, part (m+2), faces]
    omega

private theorem split_faces (m n : Nat) (p q : List Nat → Prop)
    [DecidablePred p] [DecidablePred q] (sub : ∀ xs, p xs → q xs) :
    faces m n (fun xs => decide (q xs ∧ ¬ p xs)) +
      faces m n (fun xs => decide (p xs)) = faces m n (fun xs => decide (q xs)) := by
  induction n generalizing p q with
  | zero =>
    by_cases hp : p []
    · simp [faces, hp, sub [] hp]
    · simp [faces, hp]
  | succ n ih =>
    have part (a : Nat) :
        faces m n (fun xs => decide (q (a::xs) ∧ ¬ p (a::xs))) +
        faces m n (fun xs => decide (p (a::xs))) = faces m n (fun xs => decide (q (a::xs))) :=
      ih (fun xs => p (a::xs)) (fun xs => q (a::xs)) (fun xs => sub (a::xs))
    simp only [faces]
    rw [← part 0, ← part 1, ← part (m+2)]
    omega

private theorem same_window (m i : Nat) (xs : List Nat) (hi : i < xs.length - 1 - m) :
    (xs.dropLast.drop i).take (m+1) = (xs.drop i).take (m+1) := by
  rw [List.dropLast_eq_take, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem windows_dropLast {m : Nat} {xs : List Nat} (w : windows m xs) :
    windows m xs.dropLast := by
  simp only [windows, List.mem_range, List.length_dropLast] at *
  intro i hi
  rw [same_window m i xs hi]
  exact w i (by omega)

theorem last_window (m n : Nat) (xs : List Nat) (len : xs.length = m+n+1) :
    windows m xs ↔ windows m xs.dropLast ∧ ((xs.drop n).take (m+1)).sum ≤ m+2 := by
  constructor
  · exact fun h => ⟨windows_dropLast h, h n (List.mem_range.mpr (by omega))⟩
  · simp only [windows, List.mem_range, List.length_dropLast]
    rintro ⟨earlier, final⟩ i hi
    by_cases h : i = n
    · exact h.symm ▸ final
    · rw [← same_window m i xs (by omega)]
      exact earlier i (by omega)

/-- The adjacent survival difference is the count of first alarms. -/
theorem literal_alarm (m n : Nat) (hm : 2 ≤ m) :
    alarm m n = faces m (m+n+1) (fun xs => decide (windows m xs.dropLast ∧ ¬windows m xs)) := by
  have h := split_faces m (m+n+1) (windows m) (fun xs => windows m xs.dropLast)
    (fun _ => windows_dropLast)
  rw [faces_dropLast m (m+n) (fun xs => decide (windows m xs))] at h
  exact Nat.add_right_cancel ((split_alarm m n hm).trans h.symm)

/-- Equivalent formulation with an explicit strict inequality on the
last window, starting at the zero-based position n. -/
theorem literal_first_exceedance (m n : Nat) (hm : 2 ≤ m) :
    alarm m n = faces m (m+n+1) (fun xs =>
      decide (windows m xs.dropLast ∧ m+2 < ((xs.drop n).take (m+1)).sum)) := by
  rw [literal_alarm m n hm]
  apply faces_congr
  intro xs len _
  rw [decide_eq_decide, last_window m n xs len]
  refine and_congr_right fun h => ?_
  simp [h, Nat.not_le]

#print axioms faces_dropLast
#print axioms literal_alarm
#print axioms literal_first_exceedance
end EqualProcess
