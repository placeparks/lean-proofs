import Std

/-! SchurLab · Hannan Shoukat · Developed and formalized by OpenAI Codex.
The reference has exactly two unordered violations. Equal inputs count.
The finite evaluation trusts the Lean compiler and runtime. -/

namespace SchurLab.Exact
abbrev Word := Nat → Nat
def reference : String := "12145233534152554214121332434221514132353215122412454131323445251413422332243141555443131324542142245123532314551224342133214324552514353325412161214523152415455423412133243442155413235331542241245413131344515141342233124314155544326132454614226512353631425622634663321632466661425632546666161652316161665662666266364366666646363633654226666642666666661664666666366666466654666366265426666466666626666616246623666646645515646533366121662646663532654654614161362634221554162353326426412454631353445251413422331243141555443131334542142245123"

def digits : Array Nat := (reference.toList.map (fun ch => ch.toNat - '0'.toNat)).toArray
def original (i : Nat) : Nat := digits.getD (i-1) 0

def Six (f : Word) : Prop := ∀ i, 1 ≤ i → i ≤ 539 → 1 ≤ f i ∧ f i ≤ 6


def exactCheck : Bool :=
  (List.range' 1 539).all fun x =>
    decide (1 ≤ original x ∧ original x ≤ 6) &&
    ((List.range' x (540-2*x)).all fun y =>
      decide ((original x = original y ∧ original y = original (x+y)) ↔
              x = 145 ∧ (y = 145 ∨ y = 290)))

theorem exactVerified : exactCheck = true := by native_decide

theorem exactlyTwo : Six original ∧
    (∀ x y, 1 ≤ x → x ≤ y → x+y ≤ 539 →
      ((original x = original y ∧ original y = original (x+y)) ↔
        x = 145 ∧ (y = 145 ∨ y = 290))) := by
  constructor
  · intro i lo hi
    have row := List.all_eq_true.mp exactVerified i
      (List.mem_range'.mpr ⟨i-1, by omega, by omega⟩)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp row).1
  · intro x y hx hxy hz
    have row := List.all_eq_true.mp exactVerified x
      (List.mem_range'.mpr ⟨x-1, by omega, by omega⟩)
    have cell := List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 y
      (List.mem_range'.mpr ⟨y-x, by omega, by omega⟩)
    exact of_decide_eq_true cell

#print axioms exactlyTwo

end SchurLab.Exact
