import Std

namespace DigitCubes

def product (x : Nat) : Nat :=
  if x = 0 then 1
  else (max 1 (x % 10)) * product (x / 10)
termination_by x
decreasing_by omega

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => (product (orbit x t))^3


def digits : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, x => max 1 (x % 10) * digits n (x / 10)

theorem enough (n x : Nat) (h : x < 10^n) : product x = digits n x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this, product, digits]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [digits, ← ih (x / 10) (by omega), product]
    split
    · subst x; simp [product]
    · rfl

def fast : Nat → Nat
  | 0 => 55
  | t+1 => (digits 48 (fast t))^3

theorem agree (t : Nat) (h : t ≤ 10) : orbit 55 t = fast t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have small : ∀ i : Fin 10, fast i.val < 10^48 := by decide +kernel
    rw [orbit, fast, ih (by omega), enough 48 _ (small ⟨t, by omega⟩)]

-- The proposed ten-step bound in A351876 cannot be lowered.
theorem sharp : orbit 55 10 = 1 ∧ ∀ t : Fin 10, orbit 55 t.val ≠ 1 := by
  have checked : fast 10 = 1 ∧ ∀ t : Fin 10, fast t.val ≠ 1 := by decide +kernel
  exact ⟨(agree 10 (by decide)).trans checked.1,
    fun t => by rw [agree _ (by omega)]; exact checked.2 t⟩

#print axioms sharp
end DigitCubes

