/-
SchurLab · Hannan Shoukat · Lean code by OpenAI Codex
Run with Lean 4.19.0: lean -DwarningAsError=true Schur.lean

Each digit is a colour in 1..6. Positions count from 1. This file proves
existence for the length below, not an upper bound or an exact Schur number.
The last step uses native_decide, which trusts Lean's compiler and runtime.
-/
import Std

namespace SchurLab

def supplied : String := "123412"
def target : Nat := 6

def SchurFree (n : Nat) (c : Nat → Fin 6) : Prop :=
  ∀ x y : Nat, 0 < x → 0 < y → x + y ≤ n →
    ¬ (c x = c y ∧ c y = c (x + y))

def entries (s : String) : Array Nat :=
  (s.toList.map (fun ch => ch.toNat - '0'.toNat)).toArray

def colour (a : Array Nat) (x : Nat) : Fin 6 :=
  ⟨(a.getD (x - 1) 0 - 1) % 6, Nat.mod_lt _ (by decide)⟩

-- For each x, write y = x + j. The case j = 0 includes x + x = 2x.
def pairsOK (n : Nat) (c : Nat → Fin 6) : Bool :=
  (List.range n).all fun i =>
    let x := i + 1
    (List.range (n + 1 - 2 * x)).all fun j =>
      let y := x + j
      decide (¬ (c x = c y ∧ c y = c (x + y)))

theorem ordered_pair {n : Nat} {c : Nat → Fin 6} (ok : pairsOK n c = true)
    (x y : Nat) (hx : 0 < x) (hxy : x ≤ y) (hs : x + y ≤ n) :
    ¬ (c x = c y ∧ c y = c (x + y)) := by
  unfold pairsOK at ok
  have row := List.all_eq_true.mp ok (x - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hx] at row
  have cell := List.all_eq_true.mp row (y - x) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hxy, decide_eq_true_eq] using cell

theorem pairs_sound {n : Nat} {c : Nat → Fin 6} (ok : pairsOK n c = true) :
    SchurFree n c := by
  intro x y hx hy hs violation
  rcases Nat.le_total x y with h | h
  · exact ordered_pair ok x y hx h hs violation
  · apply ordered_pair ok y x hy h (by omega)
    rw [Nat.add_comm y x]
    exact ⟨violation.1.symm, violation.1.trans violation.2⟩

def check (s : String) (n : Nat) : Bool :=
  let a := entries s
  a.size == n && a.all (fun d => decide (1 ≤ d ∧ d ≤ 6)) && pairsOK n (colour a)

theorem check_sound {s : String} {n : Nat} (ok : check s n = true) :
    SchurFree n (colour (entries s)) := by
  unfold check at ok
  exact pairs_sound (Bool.and_eq_true_iff.mp ok).2

theorem checked : check supplied target = true := by native_decide

theorem witness : SchurFree target (colour (entries supplied)) :=
  check_sound checked

theorem lowerBound : ∃ c : Nat → Fin 6, ∀ x y : Nat, 0 < x → 0 < y →
    x + y ≤ target → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colour (entries supplied), witness⟩

#print axioms check_sound
#print axioms lowerBound

end SchurLab
