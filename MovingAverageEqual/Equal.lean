import Std

/-!
# Equal-weight triples and the first eleven survival probabilities

Hannan Shoukat · Formalization by OpenAI Codex.

For each reading draw one of twenty equiprobable faces independently.
One face reads 0, nine read 1 and ten read 4. The first alarm occurs at
the first triple with sum above 4.5, counting the first triple as window 1.

This certificate proves two finite integer comparisons. The interpretation
as probabilities uses independent uniform face strings. The implication
for the mean uses E[T] ≥ ∑_{n=0}^{10} P(T > n). Neither probability theory
nor the infinite tail is required by the finite checks. Lean's kernel
checks each finite comparison directly.
-/

namespace EqualTriples

inductive Reading where
  | low | mid | high

open Reading

def value : Reading → Nat
  | low => 0
  | mid => 1
  | high => 4

def pass (a b c : Reading) : Bool :=
  decide (2 * (value a + value b + value c) ≤ 9)

def draw (f : Reading → Nat) := f low + 9 * f mid + 10 * f high

-- Count the possible strings of n new faces after fixing two readings.
-- Each new face completes one window. The surviving suffix begins at b,c.
def paths : Nat → Reading → Reading → Nat
  | 0, _, _ => 1
  | n+1, a, b => draw fun c => if pass a b c then paths n b c else 0

-- count n / 20^(n+2) is the probability of passing the first n windows.
def count (n : Nat) := draw fun a => draw fun b => paths n a b
def denom (n : Nat) := 20^(n+2)

-- A nine-state memo table. We prove it agrees with the direct recursion.
structure Three (α : Type) where
  l : α
  m : α
  h : α

def tab {α : Type} (f : Reading → α) : Three α := ⟨f low, f mid, f high⟩
def get {α : Type} (t : Three α) : Reading → α
  | low => t.l
  | mid => t.m
  | high => t.h

@[simp] theorem lookup {α : Type} (f : Reading → α) (a : Reading) :
    get (tab f) a = f a := by cases a <;> rfl

def table : Nat → Three (Three Nat)
  | 0 => tab fun _ => tab fun _ => 1
  | n+1 =>
    let prev := table n
    tab fun a => tab fun b =>
      draw fun c => if pass a b c then get (get prev b) c else 0

theorem table_correct (n : Nat) (a b : Reading) :
    get (get (table n) a) b = paths n a b := by
  induction n generalizing a b with
  | zero => simp [table, paths]
  | succ n ih => simp only [table, lookup, ih, paths]

def fast (n : Nat) := draw fun a => draw fun b => get (get (table n) a) b

theorem counts_agree : count = fast := by
  funext n
  simp only [count, fast, table_correct]

-- The tail sum up to N has common denominator 20^(N+2).
def prefixSum (u : Nat → Nat) : Nat → Nat
  | 0 => u 0
  | n+1 => 20 * prefixSum u n + u (n+1)

-- p₂ − p₃ = gap / 20^5. The conjectured B = 1+p₁+p₂²/(p₂−p₃)
-- has numerator top and denominator bottom.
def gap (u : Nat → Nat) := 20 * u 2 - u 3
def top (u : Nat → Nat) := (20^4 + 20 * u 1) * gap u + 20 * (u 2)^2
def bottom (u : Nat → Nat) := 20^4 * gap u

theorem early_counts :
    (List.range 6).map count = [400,1030,10320,102510,1022800,10227700] := by
  rw [counts_agree]
  decide +kernel

/-- Equation (24) reverses at n = 3. Both products in p₄p₂ > p₃²
have denominator 20^10. -/
theorem conditional_reversal :
    0 < count 3 ∧ count 3 < 20 * count 2 ∧
    count 4 * count 2 > count 3 * count 3 := by
  rw [counts_agree]
  decide +kernel

/-- The finite sum through p₁₀ alone exceeds the bound in (25). -/
theorem finite_reversal :
    0 < bottom count ∧
    top count * 2770400 = 3482097 * bottom count ∧
    prefixSum count 10 * 2048000000000 = 2574330917873 * denom 10 ∧
    prefixSum count 10 * bottom count > top count * denom 10 := by
  rw [counts_agree]
  decide +kernel

#print axioms early_counts
#print axioms table_correct
#print axioms conditional_reversal
#print axioms finite_reversal
end EqualTriples
