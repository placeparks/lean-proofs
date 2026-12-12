import Std

/-!
Integer accounting in SiblingLoss.md, equation (2).
The parent interval is (base,base+len]. The children form (2*base,2*(base+len)].
This uses shortcut steps, including an opportunity to hit at time 0.
No distributional estimates are assumed here.
-/
namespace SiblingLoss

def step (n : Nat) := if n % 2 = 0 then n/2 else (3*n+1)/2

def pass (target n : Nat) : Nat → Bool
  | 0 => n == target
  | b+1 => (n == target) || pass target (step n) b

theorem monotone {t n a b : Nat} (hab : a ≤ b)
    (accept : pass t n a = true) : pass t n b = true := by
  induction a generalizing n b with
  | zero =>
    cases b <;> simp_all [pass]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [pass, Bool.or_eq_true] at accept ⊢
      exact accept.imp_right (ih (by omega : a ≤ b))

theorem even_success {t n a b : Nat} (lt : a < b)
    (ok : pass t n a = true) : pass t (2*n) b = true := by
  cases b with
  | zero => omega
  | succ b =>
    have h : step (2*n) = n := by unfold step; split <;> omega
    simp [pass, h, monotone (by omega : a ≤ b) ok]

theorem odd_test {n t : Nat} (pos : 0 < n) (above : t < 2*n-1) (b : Nat) :
    pass t (2*n-1) (b+1) = pass t (3*n-1) b := by
  have h : step (2*n-1) = 3*n-1 := by unfold step; split <;> omega
  simp [pass, h, show 2*n-1 ≠ t by omega]

def tot (f : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => tot f base m + f (base+m+1)

def change (p c : Nat → Bool) (n : Nat) : Nat :=
  (p n != c (2*n-1)).toNat + (p n != c (2*n)).toNat

def loss (p c : Nat → Bool) (n : Nat) : Nat :=
  (p n && !c (2*n-1)).toNat

theorem balance (p c : Nat → Bool) (inheritEven : ∀ n, p n = true → c (2*n) = true)
    (base len : Nat) :
    tot (change p c) base len + 2 * tot (fun n => (p n).toNat) base len =
    2 * tot (loss p c) base len +
      tot (fun n => (c n).toNat) (2*base) (2*len) := by
  induction len with
  | zero => simp [tot]
  | succ m ih =>
    have pair (n : Nat) :
        change p c n + 2 * (p n).toNat =
        2 * loss p c n + (c (2*n-1)).toNat + (c (2*n)).toNat := by
      have he := inheritEven n
      unfold change loss
      cases hp : p n <;> cases ho : c (2*n-1) <;> cases hv : c (2*n) <;>
        simp_all only [Bool.false_eq_true, false_implies, true_implies] <;> decide
    have h := pair (base+m+1)
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    simp only [tot]
    rw [show 2*base+2*m+1 = 2*(base+m+1)-1 by omega,
        show 2*base+(2*m+1)+1 = 2*(base+m+1) by omega]
    omega

theorem octave (i t : Nat) :
    let p := fun n => pass t n (5*i)
    let c := fun n => pass t n (5*(i+1))
    tot (change p c) (2^i) (2^i) + 2*tot (fun n => (p n).toNat) (2^i) (2^i) =
    2*tot (loss p c) (2^i) (2^i) +
      tot (fun n => (c n).toNat) (2^(i+1)) (2^(i+1)) := by
  dsimp only
  rw [Nat.pow_succ, Nat.mul_comm (2^i) 2]
  exact balance (fun n => pass t n (5*i)) (fun n => pass t n (5*(i+1)))
    (fun _ => even_success (by omega : 5*i < 5*(i+1))) _ _

#print axioms octave
#print axioms odd_test
end SiblingLoss
