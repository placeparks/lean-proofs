import Std

/-!
Finite identities for the shortcut Collatz map. The odd count uses the inputs
at times 0 through r-1. A visit at time zero counts toward the deadline.
No probability estimate or assumption of convergence is used.
-/
namespace Pointwise

def step (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1) / 2

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | r+1 => step (orbit x r)

def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => oddCount x r + orbit x r % 2

private theorem step_shift (x m : Nat) :
    step (x + 2*m) = step x + 3^(x%2)*m := by
  unfold step
  by_cases h : x % 2 = 0
  · rw [if_pos h, h, Nat.pow_zero, Nat.one_mul]
    split <;> omega
  · rw [if_neg h, show x % 2 = 1 by omega, Nat.pow_one]
    split <;> omega

theorem prefix_shift (x r m : Nat) :
    oddCount (x + 2^r*m) r = oddCount x r ∧
    orbit (x + 2^r*m) r = orbit x r + 3^(oddCount x r)*m := by
  induction r generalizing m with
  | zero => simp [oddCount, orbit]
  | succ r ih =>
    obtain ⟨count, pos⟩ := ih (2*m)
    rw [Nat.mul_left_comm (3^oddCount x r) 2 m] at pos
    rw [Nat.pow_succ, Nat.mul_assoc, oddCount, oddCount, orbit, orbit,
        count, pos, step_shift, Nat.pow_add, Nat.mul_assoc]
    constructor
    · omega
    · rw [Nat.mul_left_comm]

-- The same next binary digit flips the next parity on both arms.
theorem next_parity (x r : Nat) :
    orbit (x + 2^r) r % 2 = 1 - orbit x r % 2 := by
  have h (p : Nat) : 3^p % 2 = 1 := by
    induction p with
    | zero => rfl
    | succ p ih => rw [Nat.pow_succ]; omega
  have e := (prefix_shift x r 1).2
  rw [Nat.mul_one, Nat.mul_one] at e
  rw [e]
  have := h (oddCount x r)
  omega

def Fused (x y r : Nat) :=
  oddCount x r = oddCount y r ∧ orbit x r = orbit y r

theorem fusion_shift (x y r m : Nat) :
    Fused (x + 2^r*m) (y + 2^r*m) r ↔ Fused x y r := by
  unfold Fused
  rw [(prefix_shift x r m).1, (prefix_shift y r m).1,
      (prefix_shift x r m).2, (prefix_shift y r m).2]
  by_cases h : oddCount x r = oddCount y r <;> simp [h]

def By (x b : Nat) := ∃ i, i ≤ b ∧ orbit x i = 1

private theorem append (x i j : Nat) : orbit x (i+j) = orbit (orbit x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

private theorem descent (x i : Nat) : x ≤ 2^i * orbit x i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have h : orbit x i ≤ 2 * step (orbit x i) := by
      unfold step
      split <;> omega
    rw [Nat.pow_succ, Nat.mul_assoc, orbit]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)

-- A loss excludes even an equal-time meeting without equal odd counts.
theorem loss_separates {n r a b : Nat} (far : 2^r < 2*n-1)
    (room : a+1 ≤ b) (parent : By n a) (child : ¬ By (2*n-1) b) :
    ∀ i ≤ r, orbit (2*n) i ≠ orbit (2*n-1) i := by
  obtain ⟨j, hj, hit⟩ := parent
  have even : orbit (2*n) 1 = n := by simp [orbit, step]
  have ok : orbit (2*n) (1+j) = 1 := by rw [append, even, hit]
  have bound := descent (2*n) (1+j)
  rw [ok, Nat.mul_one] at bound
  have late : r < 1+j := by
    apply Nat.lt_of_not_ge
    intro h
    have le : 2^(1+j) ≤ 2^r := Nat.pow_le_pow_right (by decide) h
    omega
  intro i hi meet
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i ≤ 1+j by omega)
  apply child
  exact ⟨1+j, by omega, by rw [hk, append, ← meet, ← append, ← hk, ok]⟩

theorem permanent_separates {n r : Nat} (far : 2^r < 2*n-1)
    (parent : ∃ a, By n a) (child : ¬ ∃ b, By (2*n-1) b) :
    ∀ i ≤ r, orbit (2*n) i ≠ orbit (2*n-1) i := by
  obtain ⟨a, ha⟩ := parent
  exact loss_separates far (Nat.le_refl (a+1)) ha (fun h => child ⟨a+1, h⟩)

-- The example in Pointwise.md uses the entire fourth level.
def test (x : Nat) : Nat → Bool
  | 0 => x == 1
  | b+1 => x == 1 || test (step x) b

theorem test_correct (x b : Nat) : test x b = true ↔ By x b := by
  induction b generalizing x with
  | zero => simp [test, By, orbit]
  | succ b ih =>
    rw [test, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨i, hi, hit⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨1+i, by omega, by rw [append]; exact hit⟩
    · rintro ⟨i, hi, hit⟩
      cases i with
      | zero => exact Or.inl hit
      | succ i =>
        rw [Nat.add_comm, append] at hit
        exact Or.inr ⟨i, by omega, hit⟩

theorem level_four :
    (((List.range 16).map (fun k => 17+k)).filter
      (fun n => test n 19 && !test (2*n-1) 24)).length = 4 ∧
    test 21 5 = false ∧ test 21 6 = true ∧
    test 41 68 = false ∧ test 41 69 = true := by
  decide +kernel

#print axioms test_correct
#print axioms level_four
#print axioms prefix_shift
#print axioms next_parity
#print axioms fusion_shift
#print axioms loss_separates
#print axioms permanent_separates
end Pointwise
