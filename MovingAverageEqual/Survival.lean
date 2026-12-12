import Words
import Tail

/-!
# Survival probabilities from the actual moving windows

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

namespace EqualProcess

/-- Numerator of p_n over 20^(m+n). For n = 0 there is no window. -/
def surv (m n : Nat) := literal m (m+n)

theorem all_faces (m n : Nat) : faces m n (fun _ => true) = 20^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [faces, ih, Nat.pow_succ]; omega

theorem surv_zero (m : Nat) : surv m 0 = 20^m := by
  unfold surv literal
  rw [Nat.add_zero, ← all_faces m m]
  apply faces_congr
  intro xs hx _
  simp [windows, hx]

theorem surv_eq (m n : Nat) (hm : 2 ≤ m) (hn : 1 ≤ n) : surv m n = q m (m+n) :=
  literal_eq m (m+n) hm (by omega)

#print axioms surv_zero
#print axioms surv_eq

end EqualProcess
