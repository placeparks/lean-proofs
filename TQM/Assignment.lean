import Evidence
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact finite-population assignment counts

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Fair assignment splits the three nonneutral strata into binomial groups.
The weighted sum below uses one term per triple of stratum counts. It
works for any nonnegative integer payoff on the complete arm counts,
including the indicator of a decision and scaled conditional probabilities.
-/

namespace TQM
open Potential

/-- Sum over the ways to split n distinct objects between two bins. -/
def splitSum (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n+1), n.choose u * f u (n-u)

theorem splitSum_add (n : ℕ) (f g : ℕ → ℕ → ℕ) :
    splitSum n (fun i j => f i j + g i j) = splitSum n f + splitSum n g := by
  simp only [splitSum, mul_add, Finset.sum_add_distrib]

theorem splitSum_succ (n : ℕ) (f : ℕ → ℕ → ℕ) :
    splitSum (n+1) f =
      splitSum n (fun i j => f (i+1) j) + splitSum n (fun i j => f i (j+1)) := by
  unfold splitSum
  rw [Finset.sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ', Nat.add_sub_add_right, add_mul,
    Finset.sum_add_distrib, add_assoc]
  congr 1
  rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]
  simp only [Nat.choose_succ_self, zero_mul, add_zero, Nat.choose_zero_right,
    one_mul, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show n-(i+1)+1 = n-i by omega]

/-- u control-only units in control, v treatment-only units in treatment,
w persistent units in control and z-w persistent units in treatment. -/
def assignmentCount (pay : ℕ → ℕ → ℕ) (x y z : ℕ) : ℕ :=
  splitSum x fun u _ => splitSum y fun v _ =>
    splitSum z fun w t => pay (u+w) (v+t)

private theorem add_shift (u w : ℕ) : (u+1)+w = 1+(u+w) := by omega
private theorem add_shift' (u w : ℕ) : u+(w+1) = 1+(u+w) := by omega

theorem assignment_x (pay : ℕ → ℕ → ℕ) (x y z : ℕ) :
    assignmentCount pay (x+1) y z =
      assignmentCount (fun c t => pay (1+c) t) x y z + assignmentCount pay x y z := by
  unfold assignmentCount
  rw [splitSum_succ]
  simp only [← add_shift]

theorem assignment_y (pay : ℕ → ℕ → ℕ) (x y z : ℕ) :
    assignmentCount pay x (y+1) z =
      assignmentCount pay x y z + assignmentCount (fun c t => pay c (1+t)) x y z := by
  unfold assignmentCount
  simp only [splitSum_succ, splitSum_add]
  rw [add_comm]
  simp only [← add_shift]

theorem assignment_z (pay : ℕ → ℕ → ℕ) (x y z : ℕ) :
    assignmentCount pay x y (z+1) =
      assignmentCount (fun c t => pay (1+c) t) x y z +
      assignmentCount (fun c t => pay c (1+t)) x y z := by
  unfold assignmentCount
  simp only [splitSum_succ, splitSum_add]
  simp only [← add_shift']

/-- One recurrence using only neighboring tables at the previous z.
In particular, the equality justifies natural subtraction in the algorithm. -/
theorem assignment_step (pay : ℕ → ℕ → ℕ) (x y z : ℕ) :
    assignmentCount pay x y (z+1) + 2 * assignmentCount pay x y z =
      assignmentCount pay (x+1) y z + assignmentCount pay x (y+1) z := by
  rw [assignment_x, assignment_y, assignment_z]
  omega

theorem assignment_zero (pay : ℕ → ℕ → ℕ) (x y : ℕ) :
    assignmentCount pay x y 0 = ∑ u ∈ Finset.range (x+1), x.choose u *
      (∑ v ∈ Finset.range (y+1), y.choose v * pay u v) := by
  simp [assignmentCount, splitSum]

theorem fair_assignment (os : List Potential) (pay : ℕ → ℕ → ℕ) :
    fair os.length (fun s => (pay (observed false os s) (observed true os s) : ℝ)) =
    (assignmentCount pay (os.count controlOnly) (os.count treatedOnly) (os.count both) : ℝ) /
      (2:ℝ)^(os.count controlOnly + os.count treatedOnly + os.count both) := by
  induction os generalizing pay with
  | nil => simp [fair, observed, assignmentCount, splitSum]
  | cons o os ih =>
    have c := ih (fun i j => pay (defect o false + i) j)
    have t := ih (fun i j => pay i (defect o true + j))
    rw [List.length_cons, fair]
    simp only [observed, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, zero_add]
    rw [c, t]
    cases o <;>
      simp [List.count_cons, defect, assignment_x, assignment_y, assignment_z,
        Nat.add_right_comm _ 1, pow_succ] <;> ring

#print axioms splitSum_succ
#print axioms assignment_step
#print axioms assignment_zero
#print axioms fair_assignment
end TQM
