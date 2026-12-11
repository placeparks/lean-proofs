import Std

/-!
Algebraic part of the inverse Collatz certificates.
The local inequalities and the potential ranges are hypotheses here.
They are checked separately by certify.py on finite residue spaces.
-/
namespace InverseCollatz

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x + 1) / 2
def predOdd (x : Nat) : Nat := (2*x - 1) / 3

theorem double (x : Nat) : T (2*x) = x := by
  unfold T
  split <;> omega

theorem oddInverse (x : Nat) (h : x % 3 = 2) :
    T (predOdd x) = x ∧ predOdd x % 2 = 1 := by
  unfold T predOdd
  split <;> omega

theorem nextResidue (x : Nat) (h : x % 3 = 2) :
    (x % 9 = 2 ∧ predOdd x % 3 = 1) ∨
    (x % 9 = 5 ∧ predOdd x % 3 = 0) ∨
    (x % 9 = 8 ∧ predOdd x % 3 = 2) := by
  unfold predOdd
  omega

-- When m is a multiple of 3^(k-1), changing x by 3m preserves
-- the observed residue of x and changes the odd predecessor by 2m.
theorem changeLift (x m : Nat) (h : x % 3 = 2) :
    predOdd (x + 3*m) = predOdd x + 2*m := by
  unfold predOdd
  omega

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => total f n + f n

-- A, B are signed coefficients. The upper certificates negate both.
def StepBound (A B : Int) (o l w : Nat → Int) : Prop :=
  ∀ i, l i ≤ 2 ∧ w i + 1 ≤ A * o i - B * l i + w (i+1)

theorem telescope (A B : Int) (o l w : Nat → Int)
    (h : StepBound A B o l w) (n : Nat) :
    total l n ≤ 2 * (A * total o n - B * total l n + w n - w 0) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hn := h n
    simp only [total, Int.mul_add]
    omega

-- For a full run of blocks the first pair gives strict separation
-- across 14/29. The second pair does the same for 17/35.
theorem digits17Upper (o l w : Nat → Int) (n : Nat)
    (h : StepBound (-928) (-448) o l w)
    (bound : w n - w 0 ≤ 8110) :
    1856 * total o n ≤ 895 * total l n + 16220 := by
  have := telescope _ _ _ _ _ h n
  omega

theorem digits18Lower (o l w : Nat → Int) (n : Nat)
    (h : StepBound 870 420 o l w)
    (bound : w n - w 0 ≤ 7958) :
    841 * total l n ≤ 1740 * total o n + 15916 := by
  have := telescope _ _ _ _ _ h n
  omega

theorem digits18Upper (o l w : Nat → Int) (n : Nat)
    (h : StepBound (-11900) (-5780) o l w)
    (bound : w n - w 0 ≤ 109814) :
    23800 * total o n ≤ 11559 * total l n + 219628 := by
  have := telescope _ _ _ _ _ h n
  omega

theorem digits19Lower (o l w : Nat → Int) (n : Nat)
    (h : StepBound 350 170 o l w)
    (bound : w n - w 0 ≤ 3384) :
    341 * total l n ≤ 700 * total o n + 6768 := by
  have := telescope _ _ _ _ _ h n
  omega

#print axioms double
#print axioms oddInverse
#print axioms nextResidue
#print axioms changeLift
#print axioms digits17Upper
#print axioms digits18Lower
#print axioms digits18Upper
#print axioms digits19Lower

end InverseCollatz
