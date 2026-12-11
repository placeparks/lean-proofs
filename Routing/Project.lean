import Weave

/-!
Transfer the count from binary inputs to an odd modulus.
The witnesses consist of ordered arrays and a bounded input x.
Completing each block and correcting its carry are separate obligations.
-/
namespace Window

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem periods (p k : Nat) (f : Int → Int) (hf : ∀ x, f (x+p) = f x) :
    total (p*k) (fun i => f i) = k * total p (fun i => f i) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ, splitSum, ih]
    have h := rotate p f hf ((p*k : Nat) : Int)
    simp only [Int.natCast_add]
    rw [h, Int.add_mul]; simp

theorem double_period {p : Nat} (hp : p%2 = 1) (f : Int → Int)
    (hf : ∀ x, f (x+p) = f x) :
    total p (fun i => f (2*i)) = total p (fun i => f i) := by
  have h₂ (x : Int) : f (2 * (x+p)) = f (2*x) := by
    rw [show 2*(x+p) = 2*x + p + p by omega, hf, hf]
  have he : total p (fun i => f (2*i+1)) = total p (fun i => f (2*i)) := by
    rw [← rotate p (fun i => f (2*i)) h₂ (((p:Int)+1)/2)]
    apply congrSum
    intro i _
    rw [show 2*(((p:Int)+1)/2+i) = 2*i+1+p by omega,hf]
  have h := periods p 2 f hf
  rw [Nat.mul_comm, stride, total, total, total, Int.zero_add] at h
  simp only [Nat.add_zero, Int.natCast_add, Int.natCast_mul] at h
  change total p (fun i => f (2*i)) + total p (fun i => f (2*i+1)) =
    2 * total p (fun i => f i) at h
  rw [he] at h
  omega

theorem scaled_period {p : Nat} (hp : p%2 = 1) (f : Int → Int)
    (hf : ∀ x, f (x+p) = f x) (n : Nat) :
    total p (fun i => f (2^n*i)) = total p (fun i => f i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h₂ (x : Int) : f (2 * (x+p)) = f (2*x) := by
      rw [show 2*(x+p) = 2*x + p + p by omega, hf, hf]
    rw [← double_period hp f hf, ← ih (fun x => f (2*x)) h₂]
    apply congrSum
    intro i _
    rw [Int.pow_succ,Int.mul_comm ((2:Int)^n),Int.mul_assoc]

theorem prefix_le {m n : Nat} (hm : m ≤ n) (g : Nat → Int)
    (hg : ∀ i, 0 ≤ g i) : total m g ≤ total n g := by
  have h := mono (n := n-m) (f := fun _ => 0) (g := fun i => g (m+i))
    (fun i _ => hg (m+i))
  rw [constSum,Int.mul_zero] at h
  have e := splitSum m (n-m) g
  rw [Nat.add_sub_of_le hm] at e
  omega

theorem project_estimate {p X : Nat} (hp : p%2 = 1) (hX : p ≤ X)
    (f : Int → Int) (hf : ∀ x, f (x+p) = f x) (hn : ∀ x, 0 ≤ f x)
    (h : 2^57 * total X (fun i => f (2^64*i)) ≤ X) :
    2^56 * total p (fun i => f i) ≤ p := by
  let k := X / p
  have hp' : 0 < p := by omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp').mpr (by omega)
  have hkp : p*k ≤ X := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hu : X ≤ 2*(p*k) := by
    have he : X = X%p + p*k := (Nat.mod_add_div X p).symm
    have hl := Nat.mod_lt X hp'
    have hl' := Nat.mul_le_mul_left p hk
    rw [Nat.mul_one] at hl'
    omega
  have hper (x : Int) : f (2^64*(x+p)) = f (2^64*x) := by
    have aux (n : Nat) : f (2^64*x+n*p) = f (2^64*x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, hf, ih]
    rw [Int.mul_add]
    have g := aux (2^64)
    rw [show ((2^64 : Nat) : Int) = 2^64 by decide] at g
    exact g
  have hpr := prefix_le hkp (fun i => f (2^64*i)) (fun _ => hn _)
  rw [periods p k (fun x => f (2^64*x)) hper, scaled_period hp f hf] at hpr
  have hh := Int.le_trans (Int.mul_le_mul_of_nonneg_left hpr (by decide : (0:Int) ≤ 2^57)) h
  have hu' : (X:Int) ≤ 2*((p:Int)*k) := by omega
  apply Int.le_of_mul_le_mul_left _ (by omega : (0:Int) < 2*k)
  have hh' := Int.le_trans hh hu'
  rw [show (2:Int)^57 = 2*2^56 by decide] at hh'
  grind

/-- The target class y is witnessed by an ordered pair of arrays and an
input in the specified binary range. The integer v accounts for reduction
modulo p, separately from the binary carry in Diagonal. -/
def Hit (t p : Nat) (y : Int) : Prop :=
  ∃ x : Nat, x < 2^(293888*t*65536) ∧ Diagonal t 65536 x ∧
    ∃ v : Int, y = 2^64*(x:Int) + p*v

open Classical in
noncomputable def missed (t p : Nat) (y : Int) : Int :=
  if Hit t p y then 0 else 1

theorem projected {t p : Nat} (ht : 2^87 ≤ t) (hp : p%2 = 1)
    (hX : p ≤ 2^(293888*t*65536)) :
    2^56 * total p (fun i => missed t p i) ≤ p := by
  apply project_estimate hp hX
  · intro y
    have h : Hit t p (y+p) ↔ Hit t p y := by
      constructor
      · rintro ⟨x,hx,hd,v,e⟩
        exact ⟨x,hx,hd,v-1,by grind⟩
      · rintro ⟨x,hx,hd,v,e⟩
        exact ⟨x,hx,hd,v+1,by grind⟩
    unfold missed
    split <;> split <;> grind
  · intro y
    unfold missed
    split <;> omega
  · apply Int.le_trans _ (diagonal_count ht)
    apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    apply mono
    intro i hi
    have hh (h : Diagonal t 65536 i) : Hit t p (2^64*(i:Int)) :=
      ⟨i,hi,h,0,by simp⟩
    unfold missed failure
    split <;> split <;> first | omega | grind

#print axioms projected
end Window
