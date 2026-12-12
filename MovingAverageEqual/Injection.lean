import Std

/-!
# Extending the first qualifying gap

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

For j+1 high labels the j internal gaps need at least m positions.
The two end gaps can be empty. Each end forces up to m zeros, each
internal gap up to 2m. A placement with no high label is handled
separately by sending it to the unique empty placement one position
longer. Its weight stays one. A nonempty placement stays nonempty.
-/

namespace EqualGaps

def caps (m j : Nat) := m :: (List.replicate j (2*m) ++ [m])
def floors (m j : Nat) := 0 :: (List.replicate j m ++ [0])

-- Matching list lengths and a lower bound in every position.
def meets : List Nat → List Nat → Prop
  | [], [] => True
  | b::bs, x::xs => b ≤ x ∧ meets bs xs
  | _, _ => False

def qualifies : List Nat → List Nat → Prop
  | c::cs, x::xs => c ≤ x ∨ qualifies cs xs
  | _, _ => False

def forced : List Nat → List Nat → Nat
  | c::cs, x::xs => min c x + forced cs xs
  | _, xs => xs.sum

def extend : List Nat → List Nat → List Nat
  | c::cs, x::xs => if c ≤ x then (x+1) :: xs else x :: extend cs xs
  | _, xs => xs

-- Use strict excess in the image. Earlier gaps are all below their caps.
def shorten : List Nat → List Nat → List Nat
  | c::cs, x::xs => if c < x then (x-1) :: xs else x :: shorten cs xs
  | _, xs => xs

theorem recover (cs xs : List Nat) : shorten cs (extend cs xs) = xs := by
  induction cs generalizing xs with
  | nil => simp [extend, shorten]
  | cons c cs ih =>
    cases xs with
    | nil => simp [extend, shorten]
    | cons x xs =>
      by_cases h : c ≤ x
      · simp [extend, shorten, h, show c < x+1 by omega]
      · simp [extend, shorten, h, show ¬ c < x by omega, ih]

theorem injective (cs xs ys : List Nat) (h : extend cs xs = extend cs ys) : xs = ys := by
  simpa only [recover] using congrArg (shorten cs) h

theorem forced_preserved (cs xs : List Nat) :
    forced cs (extend cs xs) = forced cs xs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      by_cases h : c ≤ x
      · simp [extend, forced, h, Nat.min_eq_left h, Nat.min_eq_left (show c ≤ x+1 by omega)]
      · simp [extend, forced, h, ih]

theorem all_forced (cs xs : List Nat) (h : ¬ qualifies cs xs) :
    forced cs xs = xs.sum := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [qualifies, not_or] at h
      rw [forced, Nat.min_eq_right (Nat.le_of_not_ge h.1), ih xs h.2, List.sum_cons]

theorem one_more (cs xs : List Nat) (h : qualifies cs xs) :
    (extend cs xs).sum = xs.sum + 1 := by
  induction cs generalizing xs with
  | nil => simp [qualifies] at h
  | cons c cs ih =>
    cases xs with
    | nil => simp [qualifies] at h
    | cons x xs =>
      rw [qualifies] at h
      by_cases p : c ≤ x
      · simp only [extend, if_pos p, List.sum_cons]
        omega
      · simp only [extend, if_neg p, List.sum_cons, ih xs (h.resolve_left p), Nat.add_assoc]

theorem lower_bounds (cs bs xs : List Nat) (h : meets bs xs) :
    meets bs (extend cs xs) := by
  induction cs generalizing xs bs with
  | nil => exact h
  | cons c cs ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      cases bs with
      | nil => simp [meets] at h
      | cons b bs =>
        rw [meets] at h
        rw [extend]
        split
        · exact ⟨Nat.le.step h.1, h.2⟩
        · exact ⟨h.1, ih bs xs h.2⟩

-- Number of gaps determines the number of high labels, so different
-- placement sizes cannot collide even if their cap lists differ.
theorem same_length (cs xs : List Nat) : (extend cs xs).length = xs.length := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [extend]
      split <;> simp [ih]

theorem placement (m j : Nat) (xs : List Nat)
    (valid : meets (floors m j) xs) (good : qualifies (caps m j) xs) :
    let ys := extend (caps m j) xs
    meets (floors m j) ys ∧ ys.length = xs.length ∧
    ys.sum + (j+1) = xs.sum + (j+1) + 1 ∧
    forced (caps m j) ys = forced (caps m j) xs ∧
    shorten (caps m j) ys = xs := by
  exact ⟨lower_bounds _ _ _ valid, same_length _ _,
    by rw [one_more _ _ good]; omega, forced_preserved _ _, recover _ _⟩

theorem matched_length (bs xs : List Nat) (h : meets bs xs) :
    xs.length = bs.length := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [meets]
  | cons b bs ih =>
    cases xs with
    | nil => simp [meets] at h
    | cons x xs => exact congrArg Nat.succ (ih xs h.2)

theorem placement_injective (m j k : Nat) (xs ys : List Nat)
    (hx : meets (floors m j) xs) (hy : meets (floors m k) ys)
    (h : extend (caps m j) xs = extend (caps m k) ys) :
    j = k ∧ xs = ys := by
  have hl := congrArg List.length h
  rw [same_length, same_length, matched_length _ _ hx, matched_length _ _ hy] at hl
  simp [floors] at hl
  subst k
  exact ⟨rfl, injective _ _ _ h⟩

-- The first high cannot move earlier, preserving an initial ban on highs.
theorem prefix_ban (cs : List Nat) (x b : Nat) (xs : List Nat) (hb : b ≤ x) :
    b ≤ (extend cs (x::xs)).headD 0 := by
  cases cs with
  | nil => exact hb
  | cons c cs =>
    rw [extend]
    split <;> simp only [List.headD_cons] <;> omega

#print axioms placement
#print axioms placement_injective
#print axioms prefix_ban
#print axioms injective
#print axioms all_forced

end EqualGaps
