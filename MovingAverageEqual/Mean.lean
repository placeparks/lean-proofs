import Equal

/-!
# Exact infinite waiting time for the three-reading example

Hannan Shoukat · Formalization by OpenAI Codex.

The partial sum through n is `prefixSum count n / denom n`. This file
proves its limit exactly, using only natural-number arithmetic. We
also count the strings whose first alarm is at a specified window,
prove their total probability tends to one, and prove their first
moment converges to the same limit. Ratios are cross multiplied.
-/

namespace EqualTriples.Mean
open Reading

/-- The proposed mean is num / den. -/
def num : Nat := 2008943
def den : Nat := 1597890

/-- A candidate for the remaining wait *after subtracting one window*,
in units of 1/den. Rows and columns are the two readings already seen. -/
def extra : Reading → Reading → Nat
  | low, low => 2488310
  | low, mid => 1602110
  | low, high => 90110
  | mid, low => 1644310
  | mid, mid => 1602110
  | high, low => 204310
  | _, _ => 0

/-- Propagate the candidate along the same passing paths as in Equal.lean. -/
def residual : Nat → Reading → Reading → Nat
  | 0, a, b => extra a b
  | n+1, a, b =>
    draw fun c => if pass a b c then residual n b c else 0

def error (n : Nat) := draw fun a => draw fun b => residual n a b

private theorem scale (n : Nat) : denom (n+1) = 20 * denom n := by
  unfold denom
  rw [Nat.pow_succ, Nat.mul_comm]

/-- The Bellman equality and a strict contraction factor 13/20,
checked directly on the nine states. -/
theorem certificate (a b : Reading) :
    residual 1 a b + den * paths 1 a b = 20 * extra a b ∧
    residual 1 a b ≤ 13 * extra a b := by
  cases a <;> cases b <;> decide +kernel

private theorem combine (f g h : Reading → Nat)
    (ok : ∀ c, f c + den * g c = 20 * h c ∧ f c ≤ 13 * h c) :
    draw f + den * draw g = 20 * draw h ∧ draw f ≤ 13 * draw h := by
  have hl := ok low
  have hm := ok mid
  have hh := ok high
  unfold den at *
  unfold draw
  omega

theorem propagate (n : Nat) (a b : Reading) :
    residual (n+1) a b + den * paths (n+1) a b = 20 * residual n a b ∧
    residual (n+1) a b ≤ 13 * residual n a b := by
  induction n generalizing a b with
  | zero => exact certificate a b
  | succ n ih =>
    simp only [residual, paths]
    apply combine
    intro c
    cases hx : pass a b c with
    | false => simp
    | true => simpa only [residual, paths, if_true] using ih b c

theorem step (n : Nat) :
    error (n+1) + den * count (n+1) = 20 * error n ∧
    error (n+1) ≤ 13 * error n := by
  unfold error count
  apply combine
  intro a
  apply combine
  exact propagate n a

/-- The exact remainder of each finite survival sum, with a common
denominator den * 20^(n+2). This proves the candidate is an upper bound. -/
theorem balance (n : Nat) :
    den * prefixSum count n + error n = num * denom n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := (step n).1
    rw [prefixSum, Nat.mul_add, Nat.mul_left_comm den 20, scale]
    rw [Nat.mul_left_comm num 20]
    unfold den num at *
    omega

/-- The numerator of the residual grows at most as 13^n, whereas its
denominator grows as 20^n. -/
theorem geometric (n : Nat) : error n ≤ 13^n * error 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_trans (step n).2
    rw [Nat.pow_succ, Nat.mul_comm (13^n), Nat.mul_assoc]
    exact Nat.mul_le_mul_left 13 ih

private theorem decay (n : Nat) : (n+2) * 13^n ≤ 2 * 20^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (13^n), ← Nat.mul_assoc]
    calc
      _ ≤ (20 * (n+2)) * 13^n := Nat.mul_le_mul_right _ (by omega)
      _ = 20 * ((n+2) * 13^n) := Nat.mul_assoc _ _ _
      _ ≤ 20 * (2 * 20^n) := Nat.mul_le_mul_left 20 ih
      _ = _ := by ac_rfl

/-- The error of the nth partial sum is less than 1/(n+2). -/
theorem reciprocal (n : Nat) : (n+2) * error n < den * denom n := by
  have init : 2 * error 0 < den * 400 := by decide +kernel
  calc
    _ ≤ (n+2) * (13^n * error 0) := Nat.mul_le_mul_left _ (geometric n)
    _ = ((n+2) * 13^n) * error 0 := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 * 20^n) * error 0 := Nat.mul_le_mul_right _ (decay n)
    _ = (2 * error 0) * 20^n := by ac_rfl
    _ < (den * 400) * 20^n := Nat.mul_lt_mul_of_pos_right init (Nat.pow_pos (by decide))
    _ = den * denom n := by
      unfold denom
      rw [Nat.pow_add, show (20 : Nat)^2 = 400 from rfl]
      ac_rfl

/-- The ratios f(n)/denom(n) converge to u/v from below. For every positive
integer q, all sufficiently late partial sums lie in (u/v - 1/q, u/v].
The separate upper bound makes natural-number subtraction exact. -/
def TendsFromBelow (f : Nat → Nat) (u v : Nat) : Prop :=
  0 < v ∧ ∀ q : Nat, 0 < q → ∃ N : Nat, ∀ n ≥ N,
    0 < denom n ∧ v * f n ≤ u * denom n ∧
    q * (u * denom n - v * f n) < v * denom n

abbrev LimitFromBelow := TendsFromBelow (prefixSum count)

/-- Exact infinite survival sum for the recursive face counts. -/
theorem exact_mean : LimitFromBelow 2008943 1597890 := by
  change LimitFromBelow num den
  refine ⟨by decide, fun q _ => ⟨q, ?_⟩⟩
  intro n hn
  rw [← balance n, Nat.add_sub_cancel_left]
  exact ⟨Nat.pow_pos (by decide : 0 < 20), Nat.le_add_right _ _,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : q ≤ n+2)) (reciprocal n)⟩

/-- Count strings with exactly n passes followed by one failure. -/
def firstFail : Nat → Reading → Reading → Nat
  | 0, a, b => draw fun c => if pass a b c then 0 else 1
  | n+1, a, b => draw fun c => if pass a b c then firstFail n b c else 0

def alarm (n : Nat) := draw fun a => draw fun b => firstFail n a b

private theorem total (f g h : Reading → Nat) (ok : ∀ c, f c + g c = 20 * h c) :
    draw f + draw g = 20 * draw h := by
  have hl := ok low
  have hm := ok mid
  have hh := ok high
  unfold draw
  omega

theorem split_paths (n : Nat) (a b : Reading) :
    firstFail n a b + paths (n+1) a b = 20 * paths n a b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> decide +kernel
  | succ n ih =>
    simp only [firstFail, paths]
    apply total
    intro c
    cases hx : pass a b c with
    | false => simp
    | true => simpa only [firstFail, paths, if_true] using ih b c

theorem split_count (n : Nat) : alarm n + count (n+1) = 20 * count n := by
  unfold alarm count
  apply total
  intro a
  apply total
  exact split_paths n a

/-- Mass and first moment accumulated over alarms at windows 1 through n.
Both numerators use the common denominator 20^(n+2). -/
def mass : Nat → Nat
  | 0 => 0
  | n+1 => 20 * mass n + alarm n

def moment : Nat → Nat
  | 0 => 0
  | n+1 => 20 * moment n + (n+1) * alarm n

theorem mass_balance (n : Nat) : mass n + count n = denom n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [mass, Nat.add_assoc, split_count, ← Nat.mul_add, ih, scale]

/-- Finite tail-sum identity, with the censored strings kept explicitly. -/
theorem tail_identity (n : Nat) :
    prefixSum count n = moment n + (n+1) * count n := by
  induction n with
  | zero => simp [moment, prefixSum]
  | succ n ih =>
    rw [prefixSum, ih, Nat.mul_add, moment, Nat.succ_mul (n+1), Nat.add_assoc,
        Nat.add_assoc, ← Nat.add_assoc ((n+1) * _), ← Nat.mul_add, split_count,
        Nat.mul_left_comm (n+1) 20]

theorem normalized : TendsFromBelow mass 1 1 := by
  refine ⟨by decide, fun q _ => ⟨q+1, ?_⟩⟩
  intro n hn
  simp only [Nat.one_mul]
  refine ⟨Nat.pow_pos (by decide : 0 < 20), ?_, ?_⟩
  · rw [← mass_balance]
    exact Nat.le_add_right _ _
  rw [← mass_balance n, Nat.add_sub_cancel_left, mass_balance n]
  cases n with
  | zero => omega
  | succ n =>
    apply Nat.lt_of_mul_lt_mul_left (a := den)
    rw [Nat.mul_left_comm den q, scale, Nat.mul_left_comm den 20]
    have h := (step n).1
    calc
      _ ≤ q * (20 * error n) := Nat.mul_le_mul_left _ (by omega)
      _ = 20 * (q * error n) := Nat.mul_left_comm _ _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (by omega : q ≤ n+2)) (reciprocal n)) (by decide)

/-- A stronger rate to absorb the linear factor in the censored term. -/
private theorem quadratic (n : Nat) :
    (n+5) * (n+5) * error n < 7 * (den * denom n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have factor : (n+1+5) * (n+1+5) * 13 ≤ 20 * ((n+5) * (n+5)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    calc
      _ ≤ (n+1+5) * (n+1+5) * (13 * error n) := Nat.mul_le_mul_left _ (step n).2
      _ = (n+1+5) * (n+1+5) * 13 * error n := by ac_rfl
      _ ≤ 20 * ((n+5) * (n+5)) * error n := Nat.mul_le_mul_right _ factor
      _ = 20 * ((n+5) * (n+5) * error n) := Nat.mul_assoc _ _ _
      _ < 20 * (7 * (den * denom n)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [scale]; ac_rfl

theorem moment_balance (n : Nat) :
    den * moment n + ((n+1) * (den * count n) + error n) = num * denom n := by
  rw [← balance n, tail_identity, Nat.mul_add, Nat.mul_left_comm den (n+1), Nat.add_assoc]

/-- The sum of i times the probability of first failure at i, over positive
window numbers i, converges to the stated rational number. -/
theorem first_moment : TendsFromBelow moment 2008943 1597890 := by
  change TendsFromBelow moment num den
  refine ⟨by decide, fun q _ => ⟨7*q+1, ?_⟩⟩
  intro n hn
  rw [← moment_balance n, Nat.add_sub_cancel_left]
  refine ⟨Nat.pow_pos (by decide : 0 < 20), Nat.le_add_right _ _, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have hm : (n+2) * (den * count (n+1)) + error (n+1) ≤ (n+2) * (20 * error n) := by
      rw [← (step n).1, Nat.mul_add]
      have := Nat.le_mul_of_pos_left (error (n+1)) (by omega : 0 < n+2)
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := 7)
    calc
      _ ≤ 7 * (q * ((n+2) * (20 * error n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
      _ = 20 * ((7*q * (n+2)) * error n) := by ac_rfl
      _ ≤ 20 * ((n+5) * (n+5) * error n) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
      _ < 20 * (7 * (den * denom n)) := Nat.mul_lt_mul_of_pos_left (quadratic n) (by decide)
      _ = _ := by rw [scale]; ac_rfl

/-- The exact mean is strictly larger than the proposed bound in (25). -/
theorem mean_reversal :
    TendsFromBelow mass 1 1 ∧ TendsFromBelow moment 2008943 1597890 ∧
    LimitFromBelow 2008943 1597890 ∧ 0 < bottom count ∧
      2008943 * bottom count > 1597890 * top count := by
  refine ⟨normalized, first_moment, exact_mean, ?_⟩
  rw [counts_agree]
  decide +kernel

#print axioms balance
#print axioms geometric
#print axioms exact_mean
#print axioms tail_identity
#print axioms normalized
#print axioms first_moment
#print axioms mean_reversal
end EqualTriples.Mean
