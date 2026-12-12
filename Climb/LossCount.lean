import Std

/-!
The counting step of Pointwise §7. Each row lists the starts in one good
stopped prefix. The other starts go in the remainder. Both tests are run
on the same start, with no independence assumption.
-/
namespace LossCount

variable {α : Type} (parent child : α → Bool)

def loss (x : α) : Bool := parent x && !child x

-- Each parent success is either a child success or a directed loss.
theorem marginal (row : List α) :
    row.countP parent ≤ row.countP child + row.countP (loss parent child) := by
  induction row with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, loss]
    by_cases hp : parent x = true <;> by_cases hc : child x = true <;>
      simp [hp, hc] <;> omega

-- The conditional gap is at least p/q in each row, after clearing q.
theorem rows_bound (rows : List (List α)) (p q : Nat)
    (gap : ∀ row ∈ rows,
      p * row.length + q * row.countP child ≤ q * row.countP parent) :
    p * rows.flatten.length ≤ q * rows.flatten.countP (loss parent child) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have first := gap row (by simp)
    have upper := Nat.mul_le_mul_left q (marginal parent child row)
    rw [Nat.mul_add] at upper
    have rest := ih (fun r hr => gap r (by simp [hr]))
    rw [List.flatten_cons, List.length_append, List.countP_append,
        Nat.mul_add, Nat.mul_add]
    omega

-- A permutation accounts for every start exactly once when the population
-- has no duplicates. The result also works with repeated observations.
-- Good mass ≥ a/b and conditional gap ≥ p/q imply loss mass ≥ (a/b)(p/q).
theorem loss_bound (population : List α) (rows : List (List α)) (other : List α)
    (partition : (rows.flatten ++ other).Perm population) (a b p q : Nat)
    (mass : a * population.length ≤ b * rows.flatten.length)
    (gap : ∀ row ∈ rows,
      p * row.length + q * row.countP child ≤ q * row.countP parent) :
    (a*p) * population.length ≤ (b*q) * population.countP (loss parent child) := by
  have subset : rows.flatten.countP (loss parent child) ≤
      population.countP (loss parent child) := by
    rw [← partition.countP_eq, List.countP_append]
    omega
  have lower := rows_bound parent child rows p q gap
  rw [Nat.mul_assoc, Nat.mul_left_comm a, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left p mass) (by
    rw [Nat.mul_left_comm p b]
    exact Nat.mul_le_mul_left b (Nat.le_trans lower (Nat.mul_le_mul_left q subset)))

#print axioms marginal
#print axioms rows_bound
#print axioms loss_bound
end LossCount
