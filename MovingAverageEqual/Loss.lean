import Early

/-!
# A uniform lower bound for every later survival ratio

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Write X(n) = 10 q(n) - q(n+1), a signed count deficit. All statements
below move negative terms across the comparison, so no truncated subtraction
is involved. The delayed recurrence propagates the bound indefinitely.
-/

namespace EqualProcess

/-- X(m+i+1) + 90 h(i,m) = X(m+i) + 10 X(i). -/
theorem delay (m i : Nat) :
    10 * q m (m+i+1) + 90 * h m i m + q m (m+i+1) + 10 * q m (i+1) =
    q m (m+i+1+1) + 10 * q m (m+i) + 100 * q m i := by
  have a := q_step m (m+i)
  have b := q_step m (m+i+1)
  rw [high_long] at a
  rw [o_delta, show m+i+1 = m+(i+1) by omega, high_long, ← Nat.add_assoc m i 1] at b
  omega

theorem baseline (m n : Nat) : 10^n ≤ q m n ∧ ∀ b, 10^n ≤ o m n b := by
  induction n with
  | zero => simp [zero_q, zero_o]
  | succ n ih =>
    have hf : 10^(n+1) ≤ q m (n+1) := by
      rw [q_step, Nat.pow_succ]
      have := ih.2 m
      omega
    refine ⟨hf, ?_⟩
    intro b
    cases b with
    | zero => exact hf
    | succ b =>
      rw [o_step, Nat.pow_succ]
      have := ih.2 m
      have := ih.2 b
      omega

/-- An auxiliary bound on the delayed contribution. -/
theorem coarse (m i : Nat) (hm : 2 ≤ m) :
    10 * q m (m+i) ≤ q m (m+i+1) + 100 * (m * 10^i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      have := loss_m m hm
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      omega
    | succ i =>
      have prev := ih i (by omega)
      have small : 10 * q m i ≤ q m (i+1) + 90 * (m * 10^i) := by
        by_cases hle : i ≤ m
        · rw [q_short m i (by omega), q_short m (i+1) (by omega), Nat.pow_succ]
          have : m ≤ m * 10^i := Nat.le_mul_of_pos_right m (Nat.pow_pos (by decide))
          omega
        · have lo := ih (i-m) (by omega)
          rw [show m+(i-m) = i by omega] at lo
          have pw : (m * 10^(i-m)) * 10 ≤ m * 10^i := by
            rw [Nat.mul_assoc, ← Nat.pow_succ]
            exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) (by omega))
          omega
      have := delay m i
      rw [← Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc m]
      omega

/-- Uniform bound on X(2m+i) in units of tri(m) * 10^i.
The reference at i = 0 needs the larger constant. -/
theorem all_loss (m i : Nat) (hm : 2 ≤ m) :
    10 * q m (2*m+i) ≤ q m (2*m+i+1) + 900 * (tri m * 10^i) ∧
    (0 < i → 10 * q m (2*m+i) ≤ q m (2*m+i+1) + 290 * (tri m * 10^i)) := by
  induction i with
  | zero =>
    have := loss_ref m hm
    rw [tri] at this
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    omega
  | succ i ih =>
    have step := delay m (m+i)
    rw [show m+(m+i) = 2*m+i by omega] at step
    have small := coarse m i hm
    have tr := Nat.mul_le_mul_right (10^i) (tri_double m hm)
    rw [Nat.mul_assoc] at tr
    rw [← Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc (tri m)]
    omega

/-- A ratio certificate with denominator 20 * 10^(2m).
This form also applies with a specified prefix state. -/
def Later (m a b : Nat) : Prop :=
  0 < a ∧ 10 * (10^(2*m) * a) ≤ 10^(2*m) * b + 290 * (tri m * a)

theorem later_free (m i : Nat) (hm : 2 ≤ m) (hi : 0 < i) :
    Later m (q m (2*m+i)) (q m (2*m+i+1)) := by
  have low := (baseline m (2*m+i)).1
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low, ?_⟩
  have a := Nat.mul_le_mul_left (10^(2*m)) ((all_loss m i hm).2 hi)
  rw [Nat.mul_add, Nat.mul_left_comm _ 10] at a
  have b := Nat.mul_le_mul_left (tri m) low
  rw [Nat.pow_add] at b
  rw [Nat.mul_left_comm (10^(2*m)) 290, Nat.mul_left_comm (10^(2*m)) (tri m)] at a
  omega

/-- The proposed ratio loses strictly more than 660 tri(m) in the
same units. Only the first two complete blocks are needed here. -/
theorem reference (m : Nat) (hm : 2 ≤ m) :
    10^(2*m) * q m (2*m+1) + 660 * (tri m * q m (2*m)) <
      10 * (10^(2*m) * q m (2*m)) := by
  have href := loss_ref m hm
  rw [tri] at href
  have ht := tri_double m hm
  have base : q m (2*m+1) + 690 * tri m ≤ 10 * q m (2*m) := by omega
  have a := Nat.mul_le_mul_left (10^(2*m)) base
  have pos : 0 < tri m * 10^(2*m) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have b := Nat.mul_le_mul_left (tri m) (upper_ref m hm)
  rw [Nat.mul_add, Nat.mul_left_comm _ 690, Nat.mul_comm (10^(2*m)) (tri m),
    Nat.mul_left_comm _ 10] at a
  rw [Nat.mul_left_comm _ 30, Nat.mul_left_comm _ 31] at b
  omega

/-- In probability units, b/(20a) exceeds the reference ratio by
strictly more than 370 tri(m)/(20·10^(2m)), which equals 0.185 D. -/
theorem margin (m a b : Nat) (hm : 2 ≤ m) (hl : Later m a b) :
    10^(2*m) * (a * q m (2*m+1)) + 370 * (tri m * (a * q m (2*m))) <
    10^(2*m) * (b * q m (2*m)) := by
  have r := Nat.mul_lt_mul_of_pos_left (reference m hm) hl.1
  have s := Nat.mul_le_mul_right (q m (2*m)) hl.2
  rw [Nat.mul_add, Nat.mul_left_comm a (10^(2*m)), Nat.mul_left_comm a 660,
    Nat.mul_left_comm a (tri m), Nat.mul_left_comm a 10, Nat.mul_left_comm a (10^(2*m))] at r
  rw [Nat.add_mul, Nat.mul_assoc 10, Nat.mul_assoc (10^(2*m)) a,
    Nat.mul_assoc (10^(2*m)) b, Nat.mul_assoc 290, Nat.mul_assoc (tri m)] at s
  omega

theorem strict (m a b : Nat) (hm : 2 ≤ m) (hl : Later m a b) :
    b * q m (2*m) > a * q m (2*m+1) := by
  have v := margin m a b hm hl
  apply Nat.lt_of_mul_lt_mul_left (a := 10^(2*m))
  omega

theorem reversal (m : Nat) (hm : 2 ≤ m) (n : Nat) :
    q m (2*m+n+2) * q m (2*m) > q m (2*m+n+1) * q m (2*m+1) := by
  exact strict _ _ _ hm (later_free m (n+1) hm (by omega))

/-- The deficit for a prefix that initially forbids a high label is at
most the free deficit b draws earlier. -/
theorem shift_loss (m n b : Nat) (hn : m ≤ n) :
    10 * o m (n+b) b + q m (n+1) ≤ o m (n+b+1) b + 10 * q m n := by
  induction b with
  | zero => rw [Nat.add_zero, o_zero, o_zero, Nat.add_comm]; exact Nat.le_refl _
  | succ b ih =>
    have hh := o_delta m (n+b-m)
    rw [show m+(n+b-m) = n+b by omega] at hh
    rw [← Nat.add_assoc, o_step, o_step]
    omega

theorem later_reg (m i b : Nat) (hm : 2 ≤ m) (hi : 0 < i) :
    Later m (o m (2*m+i+b) b) (o m (2*m+i+b+1) b) := by
  have low := (baseline m (2*m+i+b)).2 b
  refine ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low, ?_⟩
  have a := shift_loss m (2*m+i) b (by omega)
  have c := (all_loss m i hm).2 hi
  have w : 10 * o m (2*m+i+b) b ≤ o m (2*m+i+b+1) b + 290 * (tri m * 10^i) := by omega
  have u := Nat.mul_le_mul_left (10^(2*m)) w
  rw [Nat.mul_add, Nat.mul_left_comm _ 10, Nat.mul_left_comm _ 290,
      Nat.mul_left_comm (10^(2*m)) (tri m)] at u
  have l : 10^(2*m+i) ≤ o m (2*m+i+b) b :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) low
  rw [Nat.pow_add] at l
  have := Nat.mul_le_mul_left (tri m) l
  omega

/-- After 3m+1 new readings the stronger ratio bound holds from
every viable initial state, uniformly for all subsequent lengths. -/
theorem suffix (m n b : Nat) (hm : 2 ≤ m) (hn : 3*m+1 ≤ n) (hb : b ≤ m) :
    Later m (o m n b) (o m (n+1) b) ∧ Later m (h m n b) (h m (n+1) b) := by
  let i := n-b-2*m
  have hi : 0 < i := by unfold i; omega
  constructor
  · rw [show n = 2*m+i+b by unfold i; omega]
    exact later_reg m i b hm hi
  · rw [show n = b+(2*m+i) by unfold i; omega, high_long,
        Nat.add_assoc b, high_long]
    exact later_free m i hm hi

#print axioms reversal
#print axioms margin
#print axioms suffix

end EqualProcess
