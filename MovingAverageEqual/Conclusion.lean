import Chart
import FirstAlarm
import Pairs
import ShortTail

/-!
# Counterexamples at every span from three onward

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

All results are statements about integer counts and rational limits.
A nonnegative series has a strict lower witness once a finite partial
sum is strictly above the proposed ceiling. We prove this both for
survival sums and for the first moment of the alarm distribution.
-/

namespace EqualProcess

/-- A strict finite survival-sum witness gives an actual first-moment
witness. The integer slack survives once the censoring error is small. -/
theorem uncensor (m i : Nat) (hm : 2 ≤ m)
    (hv : 20^i * ceilingNum m < gap m * tail (surv m) (m+i)) :
    ∃ N, ∀ n ≥ N, 20^n * ceilingNum m < 20^m * (gap m * moment m n) := by
  let d := 20^(m+(m+i))
  have hd : 0 < d := Nat.pow_pos (by decide)
  obtain ⟨k, hk⟩ := moment_equiv m hm (d * gap m) (Nat.mul_pos hd (gap_pos m hm))
  refine ⟨k+(m+i), ?_⟩
  intro n hn
  have err := hk n (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, n = m+i+j := ⟨n-(m+i), by omega⟩
  rw [Nat.mul_assoc, ← Nat.add_assoc m (m+i) j, Nat.pow_add 20 (m+(m+i))] at err
  have tiny : gap m * (tail (surv m) (m+i+j) - moment m (m+i+j)) < 20^j :=
    Nat.lt_of_mul_lt_mul_left err
  rw [Nat.mul_sub] at tiny
  have ext := Nat.mul_le_mul_left (gap m) (tail_mono m (m+i) j)
  rw [Nat.mul_left_comm] at ext
  have slack := Nat.mul_le_mul_left (20^j) (show 20^i * ceilingNum m + 1 ≤
    gap m * tail (surv m) (m+i) from hv)
  rw [Nat.mul_add, Nat.mul_one] at slack
  have result : 20^j * (20^i * ceilingNum m) < gap m * moment m (m+i+j) := by omega
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_left_comm (20^i) (20^j)]
  exact Nat.mul_lt_mul_of_pos_left result (Nat.pow_pos (by decide))

/-- The first moment is the limit of nondecreasing rational partial
sums. This predicate asserts the Cauchy condition, unit total mass and a
strict lower witness. Its last line compares a finite sum of i P(T=i)
with the exact right-hand side of (25). -/
def MeanExceeds (m : Nat) : Prop :=
  (∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N,
    mass m n ≤ 20^(m+n) ∧ r * (20^(m+n) - mass m n) < 20^(m+n)) ∧
  (∀ n j, 20^j * moment m n ≤ moment m (n+j)) ∧
  (∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N, ∀ j,
    r * (moment m (n+j) - 20^j * moment m n) < 20^(m+(n+j))) ∧
  (∃ N, ∀ n ≥ N, 20^n * ceilingNum m < 20^m * (gap m * moment m n))

/-- A finite witness for (25) using survival terms through p_(8m-6).
The last index is 8k-14 in terms of the span k. -/
theorem finite_witness (m : Nat) (hm : 2 ≤ m) :
    20^(7*m-6) * ceilingNum m < gap m * tail (surv m) (8*m-6) := by
  rw [show 8*m-6 = m+(7*m-6) by omega]
  exact prefix_of_tail m (7*m-6) hm (short_tail m hm)

private theorem before_crossing (m i : Nat) (hm : 2 ≤ m)
    (ht : (20*q m (2*m)-q m (2*m+1)) * tail (fun j => q m (2*m+j)) i
      < 20^(i+1) * q m (2*m)^2) :
    gap m * tail (surv m) (m+i) < 20^i * ceilingNum m := by
  unfold ceilingNum
  rw [split_survival m i hm, Nat.mul_add, Nat.mul_add (20^i), Nat.mul_left_comm (gap m),
    show surv m m = q m (2*m) from at_ref m hm 0]
  apply Nat.add_lt_add_left
  rw [← Nat.mul_assoc, ← Nat.pow_succ]
  unfold gap
  rw [show surv m m = q m (2*m) from at_ref m hm 0, at_ref m hm 1]
  exact ht

/-- At span three the preceding cutoff does not suffice. -/
theorem preceding_fails :
    gap 2 * tail (surv 2) (2+7) < 20^7 * ceilingNum 2 :=
  before_crossing 2 7 (by decide) (by decide +kernel)

theorem mean_reversal (m : Nat) (hm : 2 ≤ m) : MeanExceeds m :=
  ⟨normalized m hm, moment_mono m, moment_cauchy m hm,
    uncensor m (7*m-6) hm (prefix_of_tail m _ hm (short_tail m hm))⟩

/-- Both conjectured inequalities fail on the same explicit law at
every k ≥ 3. The reference denominators and every p_n are positive. -/
theorem equal_weight_counterexamples (k : Nat) (hk : 3 ≤ k) :
    let m := k-1
    (∀ n, 0 < surv m n) ∧ 0 < gap m ∧
    (∀ n ≥ k, surv m (n+1) * surv m m > surv m n * surv m (m+1)) ∧
    MeanExceeds m := by
  have hm : 2 ≤ k-1 := by omega
  exact ⟨fun n => survival_positive _ n hm, gap_pos _ hm,
    fun n hn => conditional_reversal (k-1) n hm (by omega), mean_reversal _ hm⟩

#print axioms uncensor
#print axioms finite_witness
#print axioms preceding_fails
#print axioms mean_reversal
#print axioms equal_weight_counterexamples

end EqualProcess
