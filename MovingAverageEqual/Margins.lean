import Std

/-!
# Separation after perturbing weights and adding noise

Hannan Shoukat · Formalization by OpenAI Codex.

For k readings, put A = 8(k+1). Suppose the original label sum is s,
the sum of absolute errors is at most 1/4, each label is nonnegative
and every weight belongs to [1 - 1/A, 1 + 1/A]. The weighted sum lies
between (1 - 1/A)s - (1 + 1/A)/4 and (1 + 1/A)(s + 1/4). We prove the
integer inequalities that put these endpoints on the required sides
of k + 3/2 after multiplying by 4A. The real-valued comparison giving
the initial envelope and its probabilistic interpretation are in prose.
-/

namespace EqualMargins

def scale (k : Nat) := 8 * (k+1)
def cut (k : Nat) := scale k * (4 * (k+1) + 2)
def upper (k s : Nat) := (scale k + 1) * (4 * s + 1)
def lower (k s : Nat) := (scale k - 1) * (4 * s)

/-- Even the largest passing label sum clears the upper perturbation
test. The exact slack is 4k + 3 in units of 1/(4A). -/
theorem pass_slack (k : Nat) : upper k (k+1) + (4*k+3) = cut k := by
  unfold upper cut scale
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (8*(k+1)) _ 1, Nat.mul_add (8*(k+1)) (4*(k+1)) 2]
  omega

/-- The smallest failing label sum before subtracting the noise allowance. -/
theorem fail_slack (k : Nat) : lower k (k+2) = cut k + (12*k+8) := by
  unfold lower cut scale
  rw [Nat.sub_mul, Nat.one_mul, show 4*(k+2) = 4*(k+1)+4 by omega,
      Nat.mul_add (8*(k+1)) _ 4, Nat.mul_add (8*(k+1)) (4*(k+1)) 2]
  omega

theorem separation (k s : Nat) (hk : 3 ≤ k) :
    (s ≤ k+1 → upper k s < cut k) ∧
    (s ≥ k+2 → cut k + (scale k + 1) < lower k s) := by
  constructor
  · intro h
    have le : upper k s ≤ upper k (k+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 1)
    have := pass_slack k
    omega
  · intro h
    have le : lower k (k+2) ≤ lower k s :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 h)
    have := fail_slack k
    have ha : scale k = 8*(k+1) := rfl
    omega

#print axioms pass_slack
#print axioms fail_slack
#print axioms separation
end EqualMargins
