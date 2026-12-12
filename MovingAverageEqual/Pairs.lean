import Std

/-!
# Span two for finite laws

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Draw one index of a nonempty face list uniformly and independently on
each step. Entries may repeat and need not be in order. A pass means
that the sum of two consecutive readings does not exceed the limit.
The cross-products below remain meaningful even with zero survivors.
The inequalities use only integer arithmetic and no division.
-/

namespace EqualPairs

def total : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

private theorem total_le (xs : List Nat) {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem total_add (xs : List Nat) (f g : Nat → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem total_left (xs : List Nat) (a : Nat) (f : Nat → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

private theorem total_right (xs : List Nat) (f : Nat → Nat) (a : Nat) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Nat.add_mul]

private theorem exchange (xs ys : List Nat) (f : Nat → Nat → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total, ← ih, Nat.add_zero]
  | cons x xs ih =>
    simp only [total, total_add, ih]

-- A pointwise sum over a pair and its transpose controls the product of totals.
private theorem cross (xs : List Nat) (a b c d : Nat → Nat)
    (h : ∀ i j, i ≤ j → a i * b j + a j * b i ≤ c i * d j + c j * d i) :
    total xs a * total xs b ≤ total xs c * total xs d := by
  have hh : ∀ i j, a i * b j + a j * b i ≤ c i * d j + c j * d i := by
    intro i j
    rcases Nat.le_total i j with hij | hji
    · exact h i j hij
    · rw [Nat.add_comm, Nat.add_comm (c i * d j)]
      exact h j i hji
  have aux : ∀ i, a i * total xs b + total xs a * b i ≤ c i * total xs d + total xs c * d i := by
    intro i
    rw [← total_left, ← total_right, ← total_left, ← total_right, ← total_add, ← total_add]
    exact total_le xs (hh i)
  have p := total_le xs aux
  simp only [total_add, total_left, total_right] at p
  omega

def pass (limit x y : Nat) : Nat := if x+y ≤ limit then 1 else 0

def step (xs : List Nat) (limit : Nat) (f : Nat → Nat) (x : Nat) :=
  total xs fun y => pass limit x y * f y

-- The starting reading x is fixed. Each further draw completes one window.
def paths (xs : List Nat) (limit : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n+1 => step xs limit (paths xs limit n)

def count (xs : List Nat) (limit n : Nat) := total xs (paths xs limit n)

private theorem decreasing (xs : List Nat) (limit n x y : Nat) (hxy : x ≤ y) :
    paths xs limit n y ≤ paths xs limit n x := by
  cases n with
  | zero => exact Nat.le_refl 1
  | succ n =>
    apply total_le
    intro z
    change pass limit y z * paths xs limit n z ≤ pass limit x z * paths xs limit n z
    apply Nat.mul_le_mul_right
    unfold pass
    split <;> split <;> omega

private theorem shift (xs : List Nat) (limit : Nat) (f g : Nat → Nat) :
    total xs (fun x => step xs limit f x * g x) =
      total xs (fun y => f y * step xs limit g y) := by
  unfold step
  simp only [← total_right, ← total_left]
  rw [exchange xs xs (fun x y => pass limit x y * f y * g x)]
  apply congrArg (total xs)
  funext y
  apply congrArg (total xs)
  funext x
  rw [show pass limit x y = pass limit y x by simp [pass, Nat.add_comm]]
  ac_rfl

theorem count_split (xs : List Nat) (limit n k : Nat) :
    count xs limit (n+k) = total xs (fun x => paths xs limit n x * paths xs limit k x) := by
  induction k generalizing n with
  | zero => simp [count, paths]
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega, ih (n+1)]
    exact shift xs limit (paths xs limit n) (paths xs limit k)

-- Increasing the first reading truncates the second reading at a lower
-- threshold. The average of the decreasing one-step count can only rise.
private theorem nested (xs : List Nat) (limit x y : Nat) (hxy : x ≤ y) :
    paths xs limit 2 x * paths xs limit 1 y ≤ paths xs limit 1 x * paths xs limit 2 y := by
  let f := paths xs limit 1
  apply cross xs (fun i => pass limit x i * f i) (fun j => pass limit y j * 1)
    (fun i => pass limit x i * 1) (fun j => pass limit y j * f j)
  intro i j hij
  have hf : f j ≤ f i := decreasing xs limit 1 i j hij
  by_cases p : y+j ≤ limit
  · have a : x+j ≤ limit := by omega
    have b : y+i ≤ limit := by omega
    have c : x+i ≤ limit := by omega
    simp [pass, p, a, b, c, Nat.add_comm]
  · by_cases q : y+i ≤ limit
    · have a : x+i ≤ limit := by omega
      by_cases r : x+j ≤ limit <;> simp [pass, p, q, a, r, hf]
    · simp [pass, p, q]

theorem conditional_ceiling (xs : List Nat) (limit n : Nat) (hn : 1 ≤ n) :
    count xs limit (n+1) * count xs limit 1 ≤ count xs limit n * count xs limit 2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [count_split xs limit n 2, count_split xs limit n 1]
    apply cross
    intro x y hxy
    let f := paths xs limit n
    let u := paths xs limit 1
    let v := paths xs limit 2
    have h : f y ≤ f x := decreasing xs limit n x y hxy
    have p : v x * u y ≤ u x * v y := nested xs limit x y hxy
    change f x * v x * u y + f y * v y * u x ≤ f x * u x * v y + f y * u y * v x
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    simp only [hr, Nat.add_mul]
    calc
      _ = f y * (v x * u y + u x * v y) + r * (v x * u y) := by
        rw [Nat.mul_add]
        ac_rfl
      _ ≤ f y * (v x * u y + u x * v y) + r * (u x * v y) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _
      _ = _ := by
        rw [Nat.mul_add]
        ac_rfl

theorem count_zero (xs : List Nat) (limit : Nat) : count xs limit 0 = xs.length := by
  simp only [count, paths]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.length_cons, ih, Nat.add_comm]

theorem two_le_one (xs : List Nat) (limit : Nat) :
    count xs limit 2 ≤ xs.length * count xs limit 1 := by
  rw [count_split xs limit 1 1, ← count_zero xs limit]
  unfold count
  rw [← total_left]
  apply total_le
  intro x
  apply Nat.mul_le_mul_right
  apply total_le
  intro y
  change pass limit x y * 1 ≤ 1
  unfold pass
  split <;> omega

-- prefixSum n / D^(n+1) is the sum of p₀ through pₙ, D = xs.length.
def prefixSum (xs : List Nat) (limit : Nat) : Nat → Nat
  | 0 => xs.length
  | n+1 => xs.length * prefixSum xs limit n + count xs limit (n+1)

def gap (xs : List Nat) (limit : Nat) :=
  xs.length * count xs limit 1 - count xs limit 2

-- The proposed ceiling is top / (D * gap), whenever the denominator
-- is positive. Keeping one extra term in the inductive invariant makes
-- the conditional bound telescope with exact cancellation.
def top (xs : List Nat) (limit : Nat) :=
  xs.length * gap xs limit + count xs limit 1 ^ 2

theorem tail_invariant (xs : List Nat) (limit n : Nat) :
    prefixSum xs limit n * gap xs limit + count xs limit (n+1) * count xs limit 1 ≤
      xs.length ^ n * top xs limit := by
  induction n with
  | zero => simp [prefixSum, top, Nat.pow_two]
  | succ n ih =>
    let D := xs.length
    let A := count xs limit 1
    let B := count xs limit 2
    let G := gap xs limit
    let S := prefixSum xs limit n
    let C := count xs limit (n+1)
    have hG : G + B = D * A := Nat.sub_add_cancel (two_le_one xs limit)
    have h := conditional_ceiling xs limit (n+1) (by omega)
    change (D * S + C) * G + count xs limit (n+1+1) * A ≤ D ^ (n+1) * top xs limit
    calc
      _ ≤ (D * S + C) * G + C * B := Nat.add_le_add_left h _
      _ = D * S * G + C * (G + B) := by rw [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
      _ = D * (S * G + C * A) := by rw [hG, Nat.mul_add]; ac_rfl
      _ ≤ D * (D ^ n * top xs limit) := Nat.mul_le_mul_left D ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Every partial sum of the tail probabilities satisfies (25), hence so
does their supremum whenever the right-hand side is defined. The inequality
for the integer numerator at every truncation is what Lean checks here. -/
theorem finite_ceiling (xs : List Nat) (limit n : Nat) :
    prefixSum xs limit n * gap xs limit ≤ xs.length ^ n * top xs limit := by
  exact Nat.le_trans (Nat.le_add_right _ _) (tail_invariant xs limit n)

#print axioms count_split
#print axioms conditional_ceiling
#print axioms finite_ceiling

end EqualPairs
