import Window

/-!
Concatenate signed windows with arbitrary integer carries. All counts below
run over consecutive residues, even when the incoming multiplier is negative.
-/

namespace Window

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

-- An odd affine change of coordinates preserves a complete binary sum.
theorem affine (n : Nat) (q : Int) (hq : q % 2 = 1)
    (a : Int) (f : Int → Int) (hf : ∀ x, f (x + (2^n : Nat)) = f x) :
    total (2^n) (fun i => f (q*i+a)) = total (2^n) (fun i => f i) := by
  induction n generalizing f a with
  | zero =>
    simpa [total] using rotate 1 f (by simpa using hf) a
  | succ n ih =>
    rw [← rotate _ f hf a]
    rw [show (2:Nat)^(n+1) = 2 * 2^n by rw [Nat.pow_succ,Nat.mul_comm], stride, stride]
    apply congrSum
    intro j hj
    let g : Int → Int := fun x => f (a+(2*x+j))
    have hg : ∀ x, g (x+(2^n : Nat)) = g x := by
      intro x
      unfold g
      rw [show a+(2*(x+(2^n : Nat))+j) =
        a+(2*x+j)+(↑((2:Nat)^(n+1)) : Int) by rw [Nat.pow_succ, Int.natCast_mul]; omega, hf]
    let b := (q-1)/2*(j : Int)
    refine Eq.trans ?_ (ih b g hg)
    apply congrSum
    intro i _
    unfold g b
    have hd : 2 * ((q-1)/2) = q-1 := by omega
    rw [Int.natCast_add, Int.natCast_mul]
    congr 1
    grind

def word (p r : Nat → List Nat) : Int :=
  total 64 (fun j => (3:Int)^(j+1) * (weight (p j) - weight (r j)))

def rowsOK (t : Nat) (p r : Nat → List Nat) : Prop :=
  ∀ j < 64, (p j).length = 257*t+1 ∧ (r j).length = 257*t+1 ∧
    (∀ a ∈ p j, a < 293888*t) ∧ (∀ a ∈ r j, a < 293888*t)

def Packed (t : Nat) : Nat → Int → Prop
  | 0, _ => True
  | d+1, x => ∃ (p r : Nat → List Nat) (c : Int),
      rowsOK t p r ∧ x = word p r + 2^(293888*t)*c ∧ Packed t d c

open Classical in
noncomputable def missing (t d : Nat) (x : Int) : Int := if Packed t d x then 0 else 1

theorem excluded_period (t : Nat) (x : Int) :
    excluded t (x+(2^(293888*t) : Nat)) = excluded t x := by
  have h : Represented t (x+(2^(293888*t) : Nat)) ↔ Represented t x := by
    rw [Int.natCast_pow]
    constructor
    · rintro ⟨p,r,h,c,hc⟩
      exact ⟨p,r,h,c-1,by grind⟩
    · rintro ⟨p,r,h,c,hc⟩
      exact ⟨p,r,h,c+1,by grind⟩
  unfold excluded
  split <;> split <;> grind

theorem missing_le {t d : Nat} {x y c : Int} {p r : Nat → List Nat}
    (h : rowsOK t p r) (e : x = word p r + 2^(293888*t)*c) :
    missing t (d+1) (x + 2^(293888*t)*y) ≤ missing t d (c+y) := by
  have hh (hs : Packed t d (c+y)) : Packed t (d+1) (x + 2^(293888*t)*y) := by
    rw [Packed]
    exact ⟨p,r,c+y,h,by rw [e, Int.mul_add]; omega,hs⟩
  unfold missing
  split <;> split <;> first | omega | grind

/-- Every number of windows, every odd multiplier and every incoming carry. -/
theorem pack_bound {t : Nat} (ht : 64 ≤ t) (d : Nat) (q : Int)
    (hq : q % 2 = 1) (a : Int) :
    (t : Int) * total (2^(293888*t*d)) (fun i => missing t d (q*i+a)) ≤
      11211 * d * (2:Int)^(293888*t*d) := by
  induction d generalizing a with
  | zero => simp [total, missing, Packed]
  | succ d ih =>
    let B := 293888*t
    let N := (2:Int)^(B*d)
    have hN : 0 ≤ N := Int.pow_nonneg (by decide)
    let x := fun i : Nat => q*i+a
    have inside (i : Nat) :
        (t:Int) * total (2^(B*d)) (fun j => missing t (d+1) (x (2^B*j+i))) ≤
          11211*d*N + (N*t) * excluded t (x i) := by
      by_cases h : Represented t (x i)
      · have h0 : excluded t (x i) = 0 := by unfold excluded; exact ite_eq_left h
        rw [h0, Int.mul_zero, Int.add_zero]
        obtain ⟨p,r,hpr,c,e⟩ := h
        apply Int.le_trans _ (ih c)
        apply Int.mul_le_mul_of_nonneg_left _ (by omega)
        apply mono
        intro j _
        rw [show x (2^B*j+i) = x i + 2^(293888*t)*(q*j) by
          unfold x B
          rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
          grind, Int.add_comm (q * (j:Int)) c]
        exact missing_le hpr e
      · have h1 : excluded t (x i) = 1 := by unfold excluded; exact ite_eq_right h
        have hb : total (2^(B*d)) (fun j => missing t (d+1) (x (2^B*j+i))) ≤ N := by
          apply Int.le_trans (b := total (2^(B*d)) (fun _ => 1))
          · apply mono
            intro j _
            unfold missing
            split <;> omega
          · rw [constSum, Int.natCast_pow, Int.mul_one]
            exact Int.le_refl _
        have hm := Int.mul_le_mul_of_nonneg_left hb (by omega : (0:Int) ≤ t)
        rw [h1, Int.mul_one, Int.mul_comm N (t:Int)]
        have hp := Int.mul_nonneg (by omega : (0:Int) ≤ 11211*d) hN
        omega
    have hh := mono (n := 2^B) (fun i _ => inside i)
    rw [factor, distribute, constSum, factor, affine B q hq a (excluded t) (excluded_period t),
      Int.natCast_pow] at hh
    have hw := Int.mul_le_mul_of_nonneg_left (window ht) hN
    change (t:Int) * total (2^(B*(d+1))) (fun i => missing t (d+1) (x i)) ≤
      11211 * ((d+1 : Nat):Int) * (2:Int)^(B*(d+1))
    rw [Nat.mul_succ, Nat.add_comm (B*d), Nat.pow_add, stride, Int.pow_add, Int.natCast_succ]
    apply Int.le_trans hh
    change N * ((t:Int) * total (2^B) (fun i => excluded t i)) ≤
      N * (11211 * (2:Int)^B) at hw
    unfold N at *
    grind

/-- Application to the 66-step construction. This counts failures of the
window expansion, prior to diagonal assignment and completion of blocks. -/
theorem all_windows {t : Nat} (ht : 2^87 ≤ t) :
    2^57 * total (2^(293888*t*65536)) (fun i => missing t 65536 (3^67*i)) ≤
      (2:Int)^(293888*t*65536) := by
  have h := pack_bound (t := t) (by omega) 65536 (3^67) (by decide) 0
  simp only [Int.add_zero] at h
  have ht' : 0 < (t:Int) := by omega
  have hn := Int.pow_nonneg (m := 293888*t*65536) (by decide : (0:Int) ≤ 2)
  apply Int.le_of_mul_le_mul_left _ ht'
  have hh := Int.mul_le_mul_of_nonneg_left h (by decide : (0:Int) ≤ 2^57)
  have hlow : (2:Int)^57 * (11211*65536) ≤ t := by omega
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_right hlow hn)
  simp only [Int.mul_assoc] at hh ⊢
  rw [Int.mul_left_comm (t:Int)]
  exact hh

#print axioms all_windows
end Window
