import Std

/- A finite implication for the shortcut Collatz map. The successful
   trajectory is allowed to run forever. Only its partner has a cutoff. -/
namespace Delayed

def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1) / 2

def path (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => step (path x i)

def By (x b : Nat) := ∃ i, i ≤ b ∧ path x i = 1
def Joins (x y t : Nat) := ∃ i j, j ≤ t ∧ path x i = path y j

private theorem add (x i j : Nat) : path x (i+j) = path (path x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

private theorem cycle (k : Nat) : path 1 k = 1 ∨ path 1 k = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [path]
    rcases ih with h | h <;> rw [h] <;> decide

theorem bounded (x y b t : Nat) (ok : By x b) (meet : Joins x y t) :
    By y (t+b+1) := by
  obtain ⟨r, hr, hit⟩ := ok
  obtain ⟨i, j, hj, h⟩ := meet
  by_cases early : i ≤ r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le early
    exact ⟨j+d, by omega, by rw [add, ← h, ← add, hit]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ i by omega)
    rw [add, hit] at h
    rcases cycle d with one | two
    · exact ⟨j, by omega, h.symm.trans one⟩
    · exact ⟨j+1, by omega, by rw [path, ← h, two]; rfl⟩

theorem forced_apart (n i L : Nat) (good : By n (5*i))
    (late : ¬ By (2*n-1) ((L+5)*(i+1))) :
    ¬ Joins n (2*n-1) (L*(i+1)) := by
  intro meet
  obtain ⟨r, hr, hit⟩ := bounded _ _ _ _ good meet
  exact late ⟨r, by rw [Nat.add_mul]; omega, hit⟩

theorem original_loss (n i L : Nat) (hL : 5 ≤ L) (good : By n (5*i))
    (apart : ¬ Joins n (2*n-1) (L*(i+1))) :
    ¬ By (2*n-1) (5*(i+1)) := by
  obtain ⟨r, _, hx⟩ := good
  rintro ⟨s, hs, hy⟩
  exact apart ⟨r, s, Nat.le_trans hs (Nat.mul_le_mul_right _ hL), hx.trans hy.symm⟩

#print axioms forced_apart
#print axioms original_loss
end Delayed
