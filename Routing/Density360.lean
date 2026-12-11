/- The explicit localized density estimate, following Rahil Banthia's
   Level/Route/Finish.lean (2026, Apache-2.0). Modified to use the proved
   66-step seed, with revised height and clock budgets. -/
import Seed360
import Level.Advance.Window
import Level.FixedTime.RowBudget

open Finset CollatzPosDens.Level.FixedTime
namespace Route360

set_option exponentiation.threshold 512
set_option maxRecDepth 4096

theorem rowB_seed : FormAq rowB.q (268 * 2^350) (2^182) := by
  rw [rowB_q]
  exact all_seeds

/-- Both time bounds hold for the same odd starts in the open band N/5 < n < N. -/
theorem density (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 360 : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 5 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} := by
  have hc : rowB.aR 1 ≤ ((2 ^ 352 : ℕ) : ℝ) + 1 := by
    exact_mod_cast mkRow_aR_one_le rowB_range
  have ht : (3 * (2 ^ 182 : ℕ) + 2 : ℝ) ≤ ((2 ^ 352 : ℕ) : ℝ) / 100000000 := by
    norm_num
  exact Sched.band_density_of_formAq (e := 360) (c := 2 ^ 352)
    rowB_good rowB_seed hc ht (by decide) (by decide) N

#print axioms density
end Route360
