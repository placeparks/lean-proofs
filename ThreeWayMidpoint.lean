import ThreeWay

/- Hannan Shoukat's midpoint-weight argument and a linear extension.
   Exact rational coefficients are represented by integer numerators
   with a common positive denominator d. No native evaluation here. -/
namespace ThreeWay.Midpoint

-- P and Q store the last letter first. Recover the original prefix.
def row (w : Word) (k : Fin 11) (i : Letter) : Int :=
  cnt i (w.drop (10 - k.val))

def rhs (a b c : Int) (k : Fin 11) :=
  a * row P k 0 + b * row P k 1 + c * row P k 2

def fits (a b c d : Int) : Prop :=
  ∀ k, d * (row Q k 1 - row Q k 0) ≤ rhs a b c k ∧
       d * (row Q k 1 - row Q k 2) ≤ rhs a b c k

theorem halfFits : fits 1 (-2) 1 2 := by
  unfold fits
  decide +kernel

theorem scaled {a b c d : Int} (hd : 0 < d)
    (ha : 2*a = d) (hb : b = -d) (hc : 2*c = d) : fits a b c d := by
  have e : c = a := by omega
  have f : b = a * (-2) := by omega
  have g : d = a * 2 := by omega
  have pos : 0 ≤ a := by omega
  intro k
  obtain ⟨hx,hz⟩ := halfFits k
  have u := Int.mul_le_mul_of_nonneg_left hx pos
  have v := Int.mul_le_mul_of_nonneg_left hz pos
  rw [e,f,g]
  simp only [rhs,Int.mul_add,← Int.mul_assoc,Int.mul_one] at u v ⊢
  exact ⟨u,v⟩

-- Shoukat's two bounds use Y-Z at length 2 and Y-X at length 11.
theorem uniqueWeight (m d : Int) (hd : 0 < d) :
    fits m (-d) (d-m) d ↔ 2*m = d := by
  constructor
  · intro h
    have l := (h 1).2
    have u := (h 10).1
    change d * (1 - 0) ≤ m * 2 + (-d) * 0 + (d-m) * 0 at l
    change d * (4 - 3) ≤ m * 2 + (-d) * 3 + (d-m) * 6 at u
    omega
  · intro h
    exact scaled hd h rfl (by omega)

-- Just the Y-X test suffices if the coefficient form is universally
-- bounded above by the spread of its input.
def belowRange (a b c d : Int) : Prop :=
  ∀ A B C : Nat, a * A + b * B + c * C ≤ d * (spread A B C : Int)

theorem rigidity (a b c d : Int) (hr : belowRange a b c d)
    (h : ∀ k, d * (row Q k 1 - row Q k 0) ≤ rhs a b c k) :
    2*a = d ∧ b = -d ∧ 2*c = d := by
  have s := hr 1 1 1
  have t := hr 1 0 1
  have l := h 2
  have u := h 10
  change a * 1 + b * 1 + c * 1 ≤ d * 0 at s
  change a * 1 + b * 0 + c * 1 ≤ d * 1 at t
  change d * (1 - 1) ≤ a * 2 + b * 1 + c * 0 at l
  change d * (4 - 3) ≤ a * 2 + b * 3 + c * 6 at u
  omega

-- k.val + 1 is the actual prefix length.
theorem tightRows : ∀ k : Fin 11,
    (2 * (row Q k 1 - row Q k 0) = rhs 1 (-2) 1 k ↔
      k.val + 1 = 3 ∨ k.val + 1 = 11) ∧
    (2 * (row Q k 1 - row Q k 2) = rhs 1 (-2) 1 k ↔
      k.val + 1 = 2 ∨ k.val + 1 = 3 ∨ k.val + 1 = 5) := by
  decide +kernel

#print axioms tightRows
#print axioms uniqueWeight
#print axioms rigidity
end ThreeWay.Midpoint
