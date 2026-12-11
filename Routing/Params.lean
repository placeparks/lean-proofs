import Std

/-! Arithmetic for the proposed dense difference cover. The combinatorial
    argument and the density theorem are not formalized in this file. -/
namespace DenseCover
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def L : Nat := 2 * 3^62
def h : Nat := L + 1000000

theorem block_budget (n t : Nat) (hn : 2^120 ≤ n)
    (ht : n ≤ 310000*t) (hceil : 310000*t ≤ n+309999) :
    2^101 ≤ t ∧ 491520*t + h + L + 70 < 4*n ∧
    2*(1370*t + 1 + h)*62*9 ≤ 5*n ∧
    1370*t + 1 ≤ 8192*t ∧ 1370*t + 3 ≤ n := by
  unfold h L
  omega

theorem radix : 3^200 < 2^317 ∧ 1550 * 317 < 491520 := by decide

theorem losses : 8192^2 = 2^26 ∧ 240 * 2^60 < 2^75 ∧
    6*1368 ≥ 8192 + 12 := by decide

theorem rungs (q : Nat) (hq : q ≤ 2^122) :
    2^191 ≤ q + 62*2^186 ∧ q + 62*2^186 ≤ 2^192 ∧
    2^435 ≤ q + 62*2^430 ∧ q + 62*2^430 ≤ 2^436 := by
  omega

theorem contraction : 14*122 + 2*5 ≤ 9*191 ∧
    9*192 + 2*5 ≤ 4*435 := by decide

theorem seed (q : Nat) (hq : q ≤ 2^122) :
    62*2^430+1 ≤ 2^437 ∧ 4*2^430*(q + 62*2^430) ≤ 2^868 := by
  omega

theorem final_budget :
    100000000 * (3*2^437 + 2) ≤ 2^482 ∧
    5 + 2^482 + 2^868 ≤ 2^870 ∧
    212 + 3*2^868 ≤ 2^870 ∧ 870 ≤ 2^10 := by decide

#print axioms block_budget
#print axioms radix
#print axioms losses
#print axioms rungs
#print axioms contraction
#print axioms seed
#print axioms final_budget
end DenseCover
