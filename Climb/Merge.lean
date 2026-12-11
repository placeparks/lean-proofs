import Std

/-! The unbounded meeting criterion and a finite-clock obstruction.
    The counting and 3-adic arguments in README.md are separate. -/
namespace Climb

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => T (orbit x t)

def Reaches (x : Nat) : Prop := ∃ t, orbit x t = 1

theorem add (x a b : Nat) : orbit x (a+b) = orbit (orbit x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih

theorem forward (x : Nat) (h : Reaches x) : Reaches (T x) := by
  obtain ⟨t,ht⟩ := h
  cases t with
  | zero =>
    change x = 1 at ht
    subst x
    exact ⟨1, by decide⟩
  | succ t =>
    rw [Nat.add_comm, add] at ht
    exact ⟨t, ht⟩

theorem forward_many (x t : Nat) (h : Reaches x) : Reaches (orbit x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact forward _ ih

def MeetsSmaller (x : Nat) : Prop :=
  ∃ y i j, 0 < y ∧ y < x ∧ orbit x i = orbit y j

theorem collatz_iff :
    (∀ x : Nat, 0 < x → Reaches x) ↔ (∀ x : Nat, 1 < x → MeetsSmaller x) := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := h x (by omega)
    exact ⟨1,i,0,by decide,hx,hi⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases one : x = 1
      · exact ⟨0, one⟩
      obtain ⟨y,i,j,hy,lt,eq⟩ := h x (by omega)
      obtain ⟨r,hr⟩ := forward_many y j (ih y lt hy)
      exact ⟨i+r, by rw [add, eq, hr]⟩

def Rising (x k : Nat) : Prop := ∀ i < k, orbit x i % 2 = 1

theorem stays_ahead (x y k : Nat) (lt : y < x) (rise : Rising x k) :
    orbit y k < orbit x k := by
  induction k with
  | zero => exact lt
  | succ k ih =>
    have p := ih (fun i hi => rise i (by omega))
    have h := rise k (by omega)
    simp only [orbit, T]
    split <;> split <;> omega

theorem rising_mono (x k t : Nat) (rise : Rising x k) (ht : t ≤ k) :
    orbit x t ≤ orbit x k := by
  induction k with
  | zero =>
    have : t = 0 := by omega
    subst t
    exact Nat.le_refl _
  | succ k ih =>
    by_cases he : t = k+1
    · subst t
      exact Nat.le_refl _
    have p := ih (fun i hi => rise i (by omega)) (by omega)
    have h := rise k (by omega)
    simp only [orbit, T]
    split <;> omega

-- This only excludes clocks at most k. The research note counts starts
-- where even competitors with unlimited time cannot reach this endpoint.
theorem late_visitor (x y k t : Nat) (lt : y < x) (rise : Rising x k)
    (meet : orbit y t = orbit x k) : k < t := by
  by_cases le : t ≤ k
  · have a := stays_ahead x y t lt (fun i hi => rise i (by omega))
    have b := rising_mono x k t rise le
    omega
  · omega

#print axioms collatz_iff
#print axioms late_visitor
end Climb
