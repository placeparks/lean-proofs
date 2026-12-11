/- Independent statement check. No use of the local routing definitions. -/
import Density360

open Finset

namespace Check360

def ordinary (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
def syracuse (n : ℕ) := (3*n+1) / 2 ^ padicValNat 2 (3*n+1)

set_option exponentiation.threshold 512

theorem statement (N : ℕ) :
    ⌊(1 / 2 ^ 2 ^ 360 : ℚ) * N⌋₊ ≤
    #{s ∈ range N | N < 5 * s ∧ Odd s ∧
      (∃ j ≤ ⌊(10.42818 : ℝ) * Real.log s⌋₊, ordinary^[j] s = 1) ∧
      (∃ j ≤ ⌊(3.47606 : ℝ) * Real.log s⌋₊, syracuse^[j] s = 1)} :=
  Route360.density N

#print axioms statement
end Check360
