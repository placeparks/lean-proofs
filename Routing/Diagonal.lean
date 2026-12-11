import Std

/-! Discrete checks for the 66-step construction. No upstream dependencies.
    These do not formalize the counting argument or the density theorem. -/
namespace DiagonalRouting
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def q : Nat := 3984360917365285336676777750216164893 + 1
def L : Nat := 2 * 3^66
def h : Nat := L + 1000
def D : Nat := 65536
def width (t : Nat) := 293888*t
def cost (t : Nat) := (D+63)*(257*t+1)+h

def signedPowers : List Nat :=
  (List.range 64).flatMap fun i =>
    let a := 3^(i+1) % 256
    [a, 256-a]

theorem alphabet :
    (List.range 128).all (fun i => signedPowers.contains (2*i+1)) = true := by
  decide +kernel

theorem sizes (n t : Nat) (hn : 2^121 ≤ n)
    (ht : n ≤ D*724*256*t) (hc : D*724*256*t ≤ n+(D*724*256-1)) :
    2^87 ≤ t ∧ 704*cost t ≤ n ∧ D*width t+h+L+134 < 4*n ∧
    257*t+1 ≤ width t ∧ cost t + 2 ≤ n := by
  unfold cost width D h L at *
  omega

theorem radix : 3^724 < 2^1148 ∧ 1148*256 = 293888 ∧
    2*66*16 = 704*3 := by decide

theorem concentration :
    65536*9 = 2*(293888+1024) ∧ 65536*49 < 4*1024^2 ∧
    65536 = 256*256 ∧
    2*65536*(1+128*256)*2^53 < 2^87 := by decide

-- Position of a slot in window i, with dummy windows at both ends.
def slot (w i p : Int) : Int :=
  if i < 0 then 64+i
  else if i < 65536 then 64+i*w+p
  else 64+65536*w+(i-65536)

theorem next_slot (w i p r : Int)
    (hp : 0 ≤ p ∧ p < w) (hr : 0 ≤ r ∧ r < w) :
    slot w i p < slot w (i+1) r := by
  unfold slot
  rw [Int.add_mul, Int.one_mul]
  repeat' first | omega | split
  all_goals
    first
    | (have e : i = -1 := by omega
       subst i
       simp
       omega)
    | (have e : i = 65535 := by omega
       subst i
       omega)

theorem carry_identity :
    3^63*(2^7+3*2^4-2^3-3*2) = 2*3^67 := by decide

theorem rungs :
    2^121 ≤ q ∧ q ≤ 2^122 ∧
    3*2^144 ≤ q+66*3*2^138 ∧ q+66*3*2^138 ≤ 2^146 ∧
    2^181 ≤ q+66*2^175 ∧ q+66*2^175 ≤ 2^182 := by decide

theorem margins :
    19*122+6 ≤ 16*145+4 ∧ 2^4*2^16 ≤ 3^16 ∧
    16*146+6 ≤ 13*181 := by decide

theorem seed_budget :
    66*2^175+1 ≤ 2^182 ∧ 4*2^175*(q+66*2^175) ≤ 268*2^350 ∧
    4*2^121 > 100000+2*66 ∧ 100000*2^175 > 66177 := by decide

theorem final_budget :
    100000000*(3*2^182+2) ≤ 2^352 ∧
    5+2^352+268*2^350 ≤ 2^360 ∧ 212+3*(268*2^350) ≤ 2^360 ∧
    360 ≤ 2^9 := by decide

#print axioms alphabet
#print axioms sizes
#print axioms radix
#print axioms concentration
#print axioms next_slot
#print axioms carry_identity
#print axioms rungs
#print axioms margins
#print axioms seed_budget
#print axioms final_budget
end DiagonalRouting
