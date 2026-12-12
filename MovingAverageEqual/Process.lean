import Std

/-!
# Face counts for the equal-weight chart

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
A zero has one face, a one has nine, a high label has ten. A high
label cannot be within m positions of another nonzero label.
-/
namespace EqualProcess

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

inductive State where
  | free
  | ordinary (remainingMinusOne : Nat)
  | forced (remainingMinusOne : Nat)
  deriving DecidableEq

open State

def reg : Nat → State
  | 0 => free
  | n+1 => ordinary n

def ban : Nat → State
  | 0 => free
  | n+1 => forced n

def paths (m : Nat) : Nat → State → Nat
  | 0, _ => 1
  | n+1, free => paths m n free + 9 * paths m n (reg m) + 10 * paths m n (ban m)
  | n+1, ordinary b => paths m n (reg b) + 9 * paths m n (reg m)
  | n+1, forced b => paths m n (ban b)

def q (m n : Nat) := paths m n free
def o (m n b : Nat) := paths m n (reg b)
def h (m n b : Nat) := paths m n (ban b)

theorem zero_q (m : Nat) : q m 0 = 1 := rfl
theorem zero_o (m b : Nat) : o m 0 b = 1 := by simp [o, paths]
theorem o_zero (m n : Nat) : o m n 0 = q m n := rfl

theorem q_step (m n : Nat) :
    q m (n+1) = q m n + 9 * o m n m + 10 * h m n m := rfl
theorem o_step (m n b : Nat) :
    o m (n+1) (b+1) = o m n b + 9 * o m n m := rfl

theorem high_short (m n b : Nat) (hnb : n ≤ b) : h m n b = 1 := by
  induction n generalizing b with
  | zero => simp [h, paths]
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b => exact ih b (by omega)

theorem high_long (m n b : Nat) : h m (b+n) b = q m n := by
  induction b with
  | zero => simp [h, ban, q]
  | succ b ih =>
    rw [Nat.succ_add]
    exact ih

theorem o_diff (m n i : Nat) :
    o m (i+n+1) i = o m (i+n+1) (i+1) + 10 * h m n m := by
  induction i with
  | zero => rw [Nat.zero_add, o_zero, q_step, o_step, o_zero]
  | succ i ih =>
    rw [Nat.succ_add, o_step, o_step, ih]
    omega

theorem o_delta (m n : Nat) :
    o m (m+n+1) m = 10 * o m (m+n) m + 10 * h m n m := by
  cases m with
  | zero => rw [Nat.zero_add, o_zero, o_zero, q_step, o_zero]; omega
  | succ m =>
    rw [Nat.succ_add, o_step, o_diff, Nat.succ_eq_add_one (m+n)]
    omega

end EqualProcess
