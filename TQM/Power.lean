import Assignment

/-! # Full-information power under the 80-to-40 planning scenario

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Forty defects are prevented, forty persist and none are induced. The
number of unaffected units drops out. These counts specify the potential
outcomes before independent fair assignment. The probabilities here are
averages over assignments, with complete logs and sufficient review.
-/

namespace TQM.Power
open Potential

/-- Fixed quadratic decision. Natural subtraction takes the positive part. -/
def pass (c t : ℕ) : Bool := decide (52*(c+t)+90 ≤ (4*c-5*t)^2)

/-- The original product rule, with denominators cleared exactly. -/
def baseline (c t : ℕ) : Bool :=
  decide (20 * 50000000^c * 5150000000^t ≤ 62550881^c * 3557259257^t)

theorem baseline_iff (c t : ℕ) :
    baseline c t = true ↔
      (20:ℝ) ≤ (2*(103/100:ℝ)^4-1)^c * (1+2*(1/(103/100:ℝ)-(103/100:ℝ)^4))^t := by
  rw [baseline, decide_eq_true_eq,
    show 2*(103/100:ℝ)^4-1 = (62550881:ℝ)/50000000 by norm_num,
    show 1+2*(1/(103/100:ℝ)-(103/100:ℝ)^4) = (3557259257:ℝ)/5150000000 by norm_num,
    div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity), ← mul_assoc]
  norm_cast

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

/-- Factorial quotients avoid expanding the binomial recursion during
kernel evaluation. Each index is in range in the sum below. -/
private def fastSplit (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  total (fun i => n.factorial / (i.factorial * (n-i).factorial) * f i (n-i)) (n+1)

private theorem split_eq (n : ℕ) (f : ℕ → ℕ → ℕ) :
    splitSum n f = fastSplit n f := by
  rw [splitSum, fastSplit, total_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

private theorem monotone_count (pay : ℕ → ℕ → ℕ) (x z : ℕ) :
    assignmentCount pay x 0 z =
      fastSplit x (fun u _ => fastSplit z (fun w t => pay (u+w) t)) := by
  have base (f : ℕ → ℕ → ℕ) : splitSum 0 f = f 0 0 := by simp [splitSum]
  simp only [assignmentCount, base, zero_add, split_eq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem exact_count :
    assignmentCount (fun c t => (pass c t).toNat) 40 0 40 =
      649327340446148788670608 := by
  rw [monotone_count]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem baseline_count :
    assignmentCount (fun c t => (baseline c t).toNat) 40 0 40 =
      284534897434952382733722 := by
  rw [monotone_count]
  decide +kernel

theorem power_comparison (os : List Potential)
    (hx : os.count controlOnly = 40) (hy : os.count treatedOnly = 0)
    (hz : os.count both = 40) :
    fair os.length (fun s =>
      ((pass (observed false os s) (observed true os s)).toNat : ℝ)) =
        649327340446148788670608 / 1208925819614629174706176 ∧
    fair os.length (fun s =>
      ((baseline (observed false os s) (observed true os s)).toNat : ℝ)) =
        284534897434952382733722 / 1208925819614629174706176 := by
  rw [fair_assignment os (fun c t => (pass c t).toNat),
    fair_assignment os (fun c t => (baseline c t).toNat), hx, hy, hz,
    exact_count, baseline_count]
  norm_num

#print axioms baseline_iff
#print axioms exact_count
#print axioms baseline_count
#print axioms power_comparison
end TQM.Power
