import Std

namespace Collatz

-- https://lefttosolve.com/p/oeis-a004767
def Odd (m : Nat) : Prop := ∃ k : Nat, m = 2 * k + 1
def a (n : Nat) := 4 * n + 3
def nextOddStep (m : Nat) := (3 * m + 1) / 2

theorem main (m : Nat) (hm : Odd m) :
    (Odd (nextOddStep m) ∧ nextOddStep m > m) ↔ ∃ n : Nat, m = a n := by
  obtain ⟨k, hk⟩ := hm
  unfold Odd nextOddStep a
  constructor
  · rintro ⟨⟨j, hj⟩, _⟩
    -- Give Lean the index of the term, then check the arithmetic.
    refine ⟨k / 2, ?_⟩
    omega
  · rintro ⟨n, hn⟩
    -- The output is 6*n + 5, with oddness witness 3*n + 2.
    exact ⟨⟨3 * n + 2, by omega⟩, by omega⟩

-- Count odd values including the starting value.
def oddRun : Nat → Nat → Prop
  | 0, _ => True
  | r + 1, m => Odd m ∧ oddRun r (nextOddStep m)

-- A factor of three cannot supply any missing factors of two.
theorem cancelThree (r x : Nat) : 2^r ∣ 3*x ↔ 2^r ∣ x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r)]
    constructor
    · intro h
      have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (2^r)) h
      have hx : x = 2 * (x / 2) := by omega
      rw [hx, Nat.mul_left_comm 3 2] at h
      rw [hx]
      exact Nat.mul_dvd_mul_left 2 ((ih _).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))
    · exact fun h => Nat.dvd_trans h (Nat.dvd_mul_left x 3)

theorem oddRun_iff (r m : Nat) : oddRun r m ↔ 2^r ∣ m + 1 := by
  induction r generalizing m with
  | zero => simp [oddRun]
  | succ r ih =>
    rw [oddRun, ih, Nat.pow_succ, Nat.mul_comm (2^r)]
    by_cases hm : Odd m
    · rw [and_iff_right hm, Nat.mul_comm 2, ← Nat.pow_succ, ← cancelThree (r+1) (m+1)]
      have step : 3 * (m + 1) = 2 * (nextOddStep m + 1) := by
        obtain ⟨k, hk⟩ := hm
        unfold nextOddStep
        omega
      rw [step, Nat.pow_succ, Nat.mul_comm (2^r)]
      exact ⟨Nat.mul_dvd_mul_left 2, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)⟩
    · have h : ¬ 2 ∣ m + 1 := by
        unfold Odd at hm
        intro he
        exact hm ⟨m / 2, by omega⟩
      exact iff_of_false (fun p => hm p.1)
        (fun p => h (Nat.dvd_trans (Nat.dvd_mul_right 2 (2^r)) p))

-- 7 → 11 → 17 → 26. Exactly three odd values.
example : oddRun 3 7 ∧ ¬ oddRun 4 7 := by
  rw [oddRun_iff, oddRun_iff]
  decide

#print axioms main
#print axioms oddRun_iff
end Collatz
