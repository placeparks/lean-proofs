import Loss
import Tail

/-!
# A shorter finite witness using the quantitative ratio gap

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Write A = q(m, 2m), B = q(m, 2m+1). For m ≥ 3 the first reversed
comparison gives more than 11100 A of integer slack. Each additional
step multiplies that slack by at least 20. The remaining boundary term
is controlled by q(m,n) ≤ (6/5) (101/10)^n for n ≥ 2.
At m = 2 we check the shorter sum directly.
-/

namespace EqualProcess

/-- A high draw forces at least the next two draws to be zero. -/
private theorem three_step (m n : Nat) (hm : 2 ≤ m) :
    q m (n+3) ≤ 10 * q m (n+2) + 10 * q m n := by
  obtain ⟨b, rfl⟩ : ∃ b, m = b+2 := ⟨m-2, by omega⟩
  have lo : o (b+2) (n+2) (b+2) ≤ q (b+2) (n+2) :=
    (restrictions _ _ _).1
  have hi : h (b+2) (n+2) (b+2) ≤ q (b+2) n :=
    (restrictions (b+2) n b).2
  rw [q_step]
  omega

/-- A uniform exponential majorant with rational base 10.1.
The induction closes because 10 * 10.1² + 10 < 10.1³. -/
theorem envelope (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    5 * (q m n * 10^n) ≤ 6 * 101^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ 4
    · rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl
      · rw [q_short m 2 (by omega)]; decide +kernel
      · rw [q_short m 3 (by omega)]; decide +kernel
      · have s := three_step m 1 hm
        rw [q_short m (1+2) (by omega), q_short m 1 (by omega)] at s
        change q m 4 ≤ 10500 at s
        omega
    · obtain ⟨r, rfl⟩ : ∃ r, n = r+3 := ⟨n-3, by omega⟩
      have a := ih r (by omega) (by omega)
      have b := ih (r+2) (by omega) (by omega)
      have s := Nat.mul_le_mul_right (10^r) (three_step m r hm)
      rw [Nat.add_mul, Nat.mul_assoc 10, Nat.mul_assoc 10] at s
      rw [Nat.pow_add 10 r 2, Nat.pow_add 101 r 2, ← Nat.mul_assoc (q m (r+2))] at b
      rw [Nat.pow_add 10 r 3, Nat.pow_add 101 r 3, ← Nat.mul_assoc (q m (r+3))]
      omega

private theorem shrink (m : Nat) (hm : 3 ≤ m) :
    6 * 101^(9*m-5) < 5 * ((20^(7*m-7) * 11100) * 10^(9*m-5)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases base : m = 2
    · subst m; decide +kernel
    have prev := ih (by omega)
    rw [show 9*(m+1)-5 = (9*m-5)+9 by omega, show 7*(m+1)-7 = (7*m-7)+7 by omega,
        Nat.pow_add 101, Nat.pow_add 20, Nat.pow_add 10, ← Nat.mul_assoc 6]
    calc
      _ < (5 * ((20^(7*m-7) * 11100) * 10^(9*m-5))) * 101^9 :=
        Nat.mul_lt_mul_of_pos_right prev (by decide +kernel)
      _ ≤ (5 * ((20^(7*m-7) * 11100) * 10^(9*m-5))) * (20^7 * 10^9) :=
        Nat.mul_le_mul_left _ (by decide +kernel)
      _ = _ := by ac_rfl

private theorem first_gain (m : Nat) (hm : 3 ≤ m) :
    q m (2*m+1) * q m (2*m+1) + 11100 * q m (2*m) <
      q m (2*m+2) * q m (2*m) := by
  have ht : 3 ≤ tri m := tri_mono (a := 3) hm
  have hb := (baseline m (2*m+1)).1
  have t := margin m _ _ (by omega) (later_free m 1 (by omega) (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := 10^(2*m))
  rw [Nat.mul_add]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) t
  calc
    _ = 370 * (3 * (10^(2*m+1) * q m (2*m))) := by
      rw [Nat.pow_succ, show 11100 = 370 * (3 * 10) by rfl]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 370 (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ hb))

private theorem carry (a b d x y z e : Nat) (hd : d+b = 20*a)
    (step : y*b + e ≤ z*a) :
    20 * (d*x + y*a) + e ≤ d*(20*x+y) + z*a := by
  calc
    _ = d*(20*x) + y*(d+b) + e := by rw [hd, Nat.mul_add]; ac_rfl
    _ = d*(20*x+y) + (y*b + e) := by rw [Nat.mul_add y, Nat.mul_add d]; ac_rfl
    _ ≤ _ := Nat.add_le_add_left step _

/-- Telescoping comparison with an arbitrary first discrepancy e. -/
theorem weighted_slack (u : Nat → Nat) (e : Nat) (h0 : u 1 ≤ 20 * u 0)
    (h1 : u 1 * u 1 + e ≤ u 2 * u 0)
    (hs : ∀ n : Nat, u (n+2) * u 1 ≤ u (n+3) * u 0) (n : Nat) :
    20^(n+2) * u 0 ^ 2 + 20^n * e ≤
      (20 * u 0 - u 1) * tail u (n+1) + u (n+2) * u 0 := by
  have hd := Nat.sub_add_cancel h0
  induction n with
  | zero =>
    have hbase : (20 * u 0 - u 1) * u 0 + u 1 * u 0 = 20 * u 0 ^ 2 := by
      rw [← Nat.add_mul, hd, Nat.mul_assoc, Nat.pow_two]
    have st := carry (u 0) (u 1) _ (u 0) (u 1) (u 2) e hd h1
    rw [hbase, ← Nat.mul_assoc] at st
    rw [Nat.pow_zero, Nat.one_mul]
    exact st
  | succ n ih =>
    have grow := Nat.mul_le_mul_left 20 ih
    rw [Nat.mul_add, ← Nat.mul_assoc 20 _ (u 0 ^ 2), ← Nat.mul_assoc 20 _ e,
        ← Nat.pow_succ', ← Nat.pow_succ'] at grow
    exact Nat.le_trans grow (carry (u 0) (u 1) _ (tail u (n+1))
      (u (n+2)) (u (n+3)) 0 hd (hs n))

/-- The survival sum through index 8m-6 strictly exceeds the proposed
mean bound. The terms before index m cancel on both sides. -/
theorem short_tail (m : Nat) (hm : 2 ≤ m) :
    (20*q m (2*m)-q m (2*m+1)) * tail (fun i => q m (2*m+i)) (7*m-6)
      > 20^(7*m-6+1) * q m (2*m)^2 := by
  by_cases base : m = 2
  · subst m; decide +kernel
  have h3 : 3 ≤ m := by omega
  have hb : q m (2*m+1) ≤ 20 * q m (2*m) := by
    have := loss_ref m hm
    have := tri_double m hm
    rw [tri] at *
    omega
  have hs := weighted_slack (fun i => q m (2*m+i)) (11100 * q m (2*m)) hb
    (Nat.le_of_lt (first_gain m h3)) (fun n => Nat.le_of_lt (reversal m hm (n+1))) (7*m-7)
  have small : q m (9*m-5) < 20^(7*m-7) * 11100 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 10^(9*m-5))
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact Nat.lt_of_le_of_lt (envelope m _ hm (by omega)) (shrink m h3)
  have pos : 0 < q m (2*m) :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (baseline m (2*m)).1
  have err := Nat.mul_lt_mul_of_pos_right small pos
  rw [Nat.mul_assoc, show 9*m-5 = 2*m+(7*m-7+2) by omega] at err
  rw [show 7*m-6 = 7*m-7+1 by omega]
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le (Nat.add_lt_add_left err _) hs)

#print axioms envelope
#print axioms weighted_slack
#print axioms short_tail

end EqualProcess
