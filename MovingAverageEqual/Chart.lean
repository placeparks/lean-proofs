import Survival
import Loss

/-!
# Statements in the original window indexing

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

At span k = m+1 use the literal twenty-face model of Words.lean.
Write P_n = surv m n / 20^(m+n) and S_n = P_0 + ... + P_n.
The proposed upper bound is B = S_(m-1) + P_m^2 / (P_m - P_(m+1)).
Theorems use integer numerators with explicit positive denominators.
-/

namespace EqualProcess

def gap (m : Nat) := 20 * surv m m - surv m (m+1)

/-- Numerator of B over gap m * 20^(2*m). -/
def ceilingNum (m : Nat) :=
  gap m * (20 * tail (surv m) (m-1)) + 20 * (surv m m)^2

theorem at_ref (m : Nat) (hm : 2 ≤ m) (i : Nat) :
    surv m (m+i) = q m (2*m+i) := by
  rw [surv_eq m _ hm (by omega), show m+(m+i) = 2*m+i by omega]

theorem survival_positive (m n : Nat) (hm : 2 ≤ m) : 0 < surv m n := by
  cases n with
  | zero => rw [surv_zero]; exact Nat.pow_pos (by decide)
  | succ n =>
    rw [surv_eq m _ hm (by omega)]
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (baseline _ _).1

theorem gap_pos (m : Nat) (hm : 2 ≤ m) : 0 < gap m := by
  have v := loss_ref m hm
  rw [tri] at v
  have := tri_double m hm
  unfold gap
  rw [at_ref m hm 1, show surv m m = q m (2*m) from at_ref m hm 0]
  omega

/-- Every index specified in (24) reverses strictly, with a uniform gap. -/
theorem conditional_gap (m n : Nat) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    10^(2*m) * (surv m n * surv m (m+1)) + 370 * (tri m * (surv m n * surv m m)) <
      10^(2*m) * (surv m (n+1) * surv m m) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = m+i := ⟨n-m, by omega⟩
  rw [at_ref m hm i, at_ref m hm 1, show surv m m = q m (2*m) from at_ref m hm 0,
    Nat.add_assoc m i 1, at_ref m hm (i+1)]
  exact margin _ _ _ hm (later_free m i hm (by omega))

theorem conditional_reversal (m n : Nat) (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    surv m (n+1) * surv m m > surv m n * surv m (m+1) := by
  have := conditional_gap m n hm hn
  apply Nat.lt_of_mul_lt_mul_left (a := 10^(2*m))
  omega

/-- Exact split, including the no-window term. -/
theorem split_survival (m i : Nat) (hm : 2 ≤ m) :
    tail (surv m) (m+i) =
      20^i * (20 * tail (surv m) (m-1)) + tail (fun j => q m (2*m+j)) i := by
  induction i with
  | zero =>
    rw [Nat.add_zero, Nat.pow_zero, Nat.one_mul, tail,
      ← at_ref m hm 0, Nat.add_zero]
    conv => lhs; arg 2; rw [show m = (m-1)+1 by omega]
    rw [tail, show m-1+1=m by omega]
  | succ i ih =>
    rw [← Nat.add_assoc, tail, ih, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc,
        tail, Nat.add_assoc m i 1, at_ref m hm (i+1)]
    rw [Nat.add_assoc]

/-- The cleared comparison is exactly S_(m+i) > B. -/
theorem prefix_of_tail (m i : Nat) (hm : 2 ≤ m)
    (ht : (20*q m (2*m)-q m (2*m+1)) * tail (fun j => q m (2*m+j)) i
      > 20^(i+1) * q m (2*m)^2) :
    gap m * tail (surv m) (m+i) > 20^i * ceilingNum m := by
  unfold ceilingNum
  rw [split_survival m i hm, Nat.mul_add, Nat.mul_add (20^i), Nat.mul_left_comm (gap m),
    show surv m m = q m (2*m) from at_ref m hm 0]
  apply Nat.add_lt_add_left
  rw [← Nat.mul_assoc, ← Nat.pow_succ]
  unfold gap
  rw [show surv m m = q m (2*m) from at_ref m hm 0, at_ref m hm 1]
  exact ht

#print axioms gap_pos
#print axioms conditional_gap
#print axioms conditional_reversal
#print axioms prefix_of_tail

end EqualProcess
