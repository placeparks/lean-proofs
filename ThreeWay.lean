import Std

/- Words store the last item first. Item indices run from 1 to n.
   The only computational trust beyond the Lean kernel is native_decide
   for the finite lower bound. -/
namespace ThreeWay
abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev Input := Nat → Nat

def canonical : Word → Bool
  | [] => true
  | i :: p => canonical p && (i == 0 || (i == 1 && p.contains 0) ||
      (i == 2 && p.contains 1))

def valid (p : Word) : Bool := canonical p && p.contains 2

def ordered (x : Input) (n : Nat) : Prop :=
  (∀ k, 1 ≤ k → k ≤ n → 0 < x k) ∧ (∀ k, 1 ≤ k → k < n → x (k+1) ≤ x k)

def total (x : Input) (i : Letter) : Word → Nat
  | [] => 0
  | j :: p => total x i p + if j = i then x (p.length + 1) else 0

def cnt := total (fun _ => 1)

def spread (a b c : Nat) := max a (max b c) - min a (min b c)
def J (p : Word) (x : Input) := spread (total x 0 p) (total x 1 p) (total x 2 p)

def reversal (p : Word) (i j : Letter) :=
  ∃ x, ordered x p.length ∧ total x i p < total x j p

def counterexample (n : Nat) :=
  ∃ p q : Word, p.length = n ∧ q.length = n ∧ valid p = true ∧ valid q = true ∧
    p ≠ q ∧ reversal p 0 1 ∧ reversal p 0 2 ∧ reversal p 1 2 ∧
    ∀ x, ordered x n → J q x ≤ J p x

-- Remove a common baseline from each item.
def excess (p : Word) (x : Input) (i : Letter) (b : Nat) :=
  total x i p - cnt i p * b

theorem lower (p : Word) (x : Input) (i : Letter) (b : Nat)
    (h : ∀ k, 1 ≤ k → k ≤ p.length → b ≤ x k) : cnt i p * b ≤ total x i p := by
  induction p with
  | nil => simp [cnt,total]
  | cons j p ih =>
    simp only [List.length_cons] at h
    have := ih (fun k hk h' => h k hk (by omega))
    have hb := h (p.length+1) (by omega) (by omega)
    unfold cnt at *
    simp only [total,Nat.add_mul]
    split <;> simp <;> omega

theorem step (j : Letter) (p : Word) (x : Input) (i : Letter) (b : Nat)
    (h : ordered x (p.length+1)) (hb : b ≤ x (p.length+1)) :
    excess (j::p) x i b = excess p x i (x (p.length+1)) +
      cnt i (j::p) * (x (p.length+1) - b) := by
  have mono : ∀ k, 1 ≤ k → k ≤ p.length → x (p.length+1) ≤ x k := by
    intro k hk hle
    suffices ∀ m, k ≤ m → m ≤ p.length+1 → x m ≤ x k from this _ (by omega) (by omega)
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro a c
      by_cases e : k = m+1
      · simp [e]
      · exact Nat.le_trans (h.2 m (by omega) (by omega)) (ih (by omega) (by omega))
  have ht := lower p x i _ mono
  unfold excess cnt at *
  simp only [total,Nat.mul_sub,Nat.add_mul]
  have := Nat.mul_le_mul_left (total (fun _ => 1) i p) hb
  split <;> simp <;> omega

def revTest (i j : Letter) : Word → Bool
  | [] => false
  | a::p => decide (cnt i (a::p) < cnt j (a::p)) || revTest i j p

theorem rev_ok (p : Word) (i j : Letter) (h : reversal p i j) : revTest i j p = true := by
  obtain ⟨x,hx,lt⟩ := h
  apply Classical.byContradiction; intro hf
  have hh : revTest i j p = false := by cases e : revTest i j p <;> simp_all
  suffices ∀ b, (0 < p.length → b ≤ x p.length) → excess p x j b ≤ excess p x i b by
    have ht := this 0 (fun _ => Nat.zero_le _); simp [excess] at ht; omega
  clear lt hf
  induction p with
  | nil => simp [excess,total,cnt]
  | cons a p ih =>
    simp [revTest] at hh
    intro b hb0
    have hb := hb0 (by simp)
    rw [step a p x j b hx hb,step a p x i b hx hb]
    exact Nat.add_le_add (ih ⟨fun k u v => hx.1 k u (by simp; omega),
      fun k u v => hx.2 k u (by simp; omega)⟩ hh.2 _ (fun ht => hx.2 _ ht (by simp)))
      (Nat.mul_le_mul_right _ hh.1)




def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun p => [0::p,1::p,2::p]

theorem listed (p : Word) : p ∈ words p.length := by
  induction p with
  | nil => simp [words]
  | cons i p ih =>
    simp only [List.length_cons, words, List.mem_flatMap]
    refine ⟨p,ih,?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    simp only [List.mem_cons,List.cons.injEq,and_true,List.not_mem_nil,or_false]
    exact this

def ordCheck (x : Input) : Nat → Bool
  | 0 => true
  | n+1 => ordCheck x n && decide (0 < x (n+1)) && (n == 0 || decide (x (n+1) ≤ x n))

theorem ord_ok (x : Input) (n : Nat) (h : ordCheck x n = true) : ordered x n := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    simp [ordCheck] at h
    have prev := ih h.1.1
    constructor
    · intro k hk hu
      by_cases e : k = n+1
      · exact e.symm ▸ h.1.2
      · exact prev.1 k hk (by omega)
    · intro k hk hu
      by_cases e : k = n
      · subst k; exact h.2.resolve_left (by omega)
      · exact prev.2 k hk (by omega)

def inputs (n : Nat) (tests : List (List Nat)) :=
  (tests.map fun row => fun k : Nat => row[k]?.getD 0).filter fun x => ordCheck x n

def beats : List Nat → List Nat → Bool
  | a::as', b::bs => a < b || beats as' bs
  | _, _ => false

theorem noBeat (p q : Word) (xs : List Input) (h : ∀ x ∈ xs, J q x ≤ J p x) :
    beats (xs.map (J p)) (xs.map (J q)) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (by simp [hy]))
    simp [beats,hh,Nat.not_lt.mpr hx]

def eligible (p : Word) := revTest 0 1 p && revTest 0 2 p && revTest 1 2 p

def check (n : Nat) (tests : List (List Nat)) : Bool :=
  let xs := inputs n tests
  let table := ((words n).filter valid).map fun p => (p,xs.map (J p))
  table.all fun a => !eligible a.1 || table.all fun b =>
    beats a.2 b.2 || a.1 == b.1

theorem exclude (n : Nat) (tests : List (List Nat)) (hc : check n tests = true) :
    ¬ counterexample n := by
  rintro ⟨p,q,lp,lq,vp,vq,ne,h1,h2,h3,dom⟩
  have ep : eligible p = true := by simp [eligible,rev_ok _ _ _ h1,rev_ok _ _ _ h2,rev_ok _ _ _ h3]
  let xs := inputs n tests
  let table := ((words n).filter valid).map fun p => (p,xs.map (J p))
  have mem (r : Word) (l : r.length = n) (v : valid r = true) :
      (r,xs.map (J r)) ∈ table :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨l ▸ listed r,v⟩,rfl⟩
  unfold check at hc
  have ha := List.all_eq_true.mp hc _ (mem p lp vp)
  simp only [ep,Bool.not_true,Bool.false_or] at ha
  have hb := List.all_eq_true.mp ha _ (mem q lq vq)
  have hh := noBeat p q xs (fun x hx => dom x (ord_ok x n (List.mem_filter.mp hx).2))
  change (beats (xs.map (J p)) (xs.map (J q)) || p == q) = true at hb
  simp [hh,ne] at hb

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
-- Finite test inputs, with unused entry 0 at the start of each row.
-- Their adequacy is checked by Lean, independently of how they were found.
def tests0 : List (List Nat) := []
theorem small0 : ¬ counterexample 0 := exclude 0 tests0 (by native_decide)
def tests1 : List (List Nat) := []
theorem small1 : ¬ counterexample 1 := exclude 1 tests1 (by native_decide)
def tests2 : List (List Nat) := []
theorem small2 : ¬ counterexample 2 := exclude 2 tests2 (by native_decide)
def tests3 : List (List Nat) := []
theorem small3 : ¬ counterexample 3 := exclude 3 tests3 (by native_decide)
def tests4 : List (List Nat) := []
theorem small4 : ¬ counterexample 4 := exclude 4 tests4 (by native_decide)
def tests5 : List (List Nat) := [[0, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1]]
theorem small5 : ¬ counterexample 5 := exclude 5 tests5 (by native_decide)
def tests6 : List (List Nat) := [[0, 22, 22, 1, 1, 1, 1],
  [0, 22, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22, 1],
  [0, 22, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 1, 1, 1],
  [0, 43, 22, 22, 22, 1, 1],
  [0, 43, 22, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1, 1],
  [0, 43, 43, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 22, 22],
  [0, 64, 22, 22, 22, 22, 1],
  [0, 64, 22, 22, 22, 22, 22],
  [0, 64, 64, 22, 22, 22, 1],
  [0, 64, 64, 64, 43, 43, 43]]
theorem small6 : ¬ counterexample 6 := exclude 6 tests6 (by native_decide)
def tests7 : List (List Nat) := [[0, 22, 22, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 1],
  [0, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 1],
  [0, 43, 43, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 22, 22, 1],
  [0, 43, 43, 43, 43, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 22, 22],
  [0, 64, 22, 22, 22, 22, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 1],
  [0, 64, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 22, 22, 22, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 43, 43, 43, 1],
  [0, 64, 64, 64, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 22, 22, 22],
  [0, 64, 64, 64, 64, 43, 43, 43],
  [0, 85, 22, 22, 22, 22, 22, 1],
  [0, 85, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 22, 22, 22, 22, 1]]
theorem small7 : ¬ counterexample 7 := exclude 7 tests7 (by native_decide)
def tests8 : List (List Nat) := [[0, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 22, 22],
  [0, 64, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 22, 22, 22, 22, 22, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 22, 22, 22, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 1],
  [0, 64, 64, 64, 64, 64, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 43, 43, 43],
  [0, 85, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 22, 22, 22, 22, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 64, 64, 64, 64],
  [0, 106, 22, 22, 22, 22, 22, 22, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 22, 22, 22, 22, 22, 1]]
theorem small8 : ¬ counterexample 8 := exclude 8 tests8 (by native_decide)
def tests9 : List (List Nat) := [[0, 22, 22, 1, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 43, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 43, 22, 22],
  [0, 64, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 43, 1, 1, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 1, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 22, 22, 22, 1, 1, 1],
  [0, 64, 64, 64, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 43, 43, 43, 1, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 64, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 64, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 1],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 64, 64, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 64, 43, 43, 43],
  [0, 85, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 64, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 22, 22, 22, 22, 1, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 22, 22, 22, 22, 1, 1],
  [0, 85, 85, 85, 85, 22, 22, 22, 22, 1],
  [0, 85, 85, 85, 85, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 64, 64, 64, 64, 1],
  [0, 85, 85, 85, 85, 64, 64, 64, 64, 64],
  [0, 85, 85, 85, 85, 85, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 85, 64, 64, 64, 64],
  [0, 106, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 85, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 22, 22, 22, 22, 22, 1, 1],
  [0, 106, 106, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 106, 106, 22, 22, 22, 22, 22],
  [0, 127, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 127, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 127, 127, 22, 22, 22, 22, 22, 22, 1]]
theorem small9 : ¬ counterexample 9 := exclude 9 tests9 (by native_decide)
def tests10 : List (List Nat) := [[0, 22, 22, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 1, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 22, 22, 1, 1, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 22, 22, 1, 1, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 22, 22, 1, 1, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 22, 22, 1, 1, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 22, 22, 1, 1],
  [0, 43, 43, 43, 43, 43, 43, 22, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 43, 22, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 43, 22, 22, 1],
  [0, 43, 43, 43, 43, 43, 43, 43, 22, 22, 22],
  [0, 43, 43, 43, 43, 43, 43, 43, 43, 22, 22],
  [0, 64, 22, 22, 22, 1, 1, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 43, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 43, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 43, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 43, 43, 22, 22, 22, 22, 22, 1],
  [0, 64, 43, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 43, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 43, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 43, 1, 1, 1, 1, 1],
  [0, 64, 64, 43, 43, 43, 22, 22, 22, 22, 1],
  [0, 64, 64, 43, 43, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 43, 43, 1, 1, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 22, 22, 22, 22],
  [0, 64, 64, 43, 43, 43, 43, 43, 1, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 43, 43, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 22, 22, 22, 1, 1, 1, 1],
  [0, 64, 64, 64, 22, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 22, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 43, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 43, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 43, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 43, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 43, 43, 43, 1, 1, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 1, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 64, 43, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 22, 22, 22, 1, 1, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 22, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 43, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 1, 1, 1],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 22, 1],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 22, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 43, 1],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 43, 22],
  [0, 64, 64, 64, 64, 43, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 64, 22, 22, 22, 1, 1],
  [0, 64, 64, 64, 64, 64, 22, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 64, 22, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 1, 1],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 22, 22],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 43, 1],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 43, 22],
  [0, 64, 64, 64, 64, 64, 43, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 64, 64, 22, 22, 22, 1],
  [0, 64, 64, 64, 64, 64, 64, 22, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 64, 43, 43, 43, 1],
  [0, 64, 64, 64, 64, 64, 64, 43, 43, 43, 43],
  [0, 64, 64, 64, 64, 64, 64, 64, 22, 22, 22],
  [0, 64, 64, 64, 64, 64, 64, 64, 43, 43, 43],
  [0, 85, 22, 22, 22, 22, 1, 1, 1, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 43, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 43, 43, 43, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 64, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 64, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 43, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 64, 64, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 85, 22, 22, 22, 22, 1, 1, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 85, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 22, 22, 22, 22, 1, 1, 1],
  [0, 85, 85, 85, 22, 22, 22, 22, 22, 22, 1],
  [0, 85, 85, 85, 22, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 22, 22, 22, 22, 1, 1],
  [0, 85, 85, 85, 85, 22, 22, 22, 22, 22, 1],
  [0, 85, 85, 85, 85, 22, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 64, 64, 64, 64, 1, 1],
  [0, 85, 85, 85, 85, 64, 64, 64, 64, 64, 1],
  [0, 85, 85, 85, 85, 64, 64, 64, 64, 64, 64],
  [0, 85, 85, 85, 85, 85, 22, 22, 22, 22, 1],
  [0, 85, 85, 85, 85, 85, 22, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 85, 64, 64, 64, 64, 1],
  [0, 85, 85, 85, 85, 85, 64, 64, 64, 64, 64],
  [0, 85, 85, 85, 85, 85, 85, 22, 22, 22, 22],
  [0, 85, 85, 85, 85, 85, 85, 64, 64, 64, 64],
  [0, 106, 22, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 106, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 85, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 106, 85, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 85, 64, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 22, 22, 22, 22, 22, 1, 1, 1],
  [0, 106, 106, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 106, 106, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 106, 106, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 106, 22, 22, 22, 22, 22, 1, 1],
  [0, 106, 106, 106, 106, 22, 22, 22, 22, 22, 1],
  [0, 106, 106, 106, 106, 22, 22, 22, 22, 22, 22],
  [0, 106, 106, 106, 106, 106, 22, 22, 22, 22, 22],
  [0, 106, 106, 106, 106, 106, 85, 85, 85, 85, 85],
  [0, 127, 22, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 127, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 127, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 127, 106, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 127, 127, 22, 22, 22, 22, 22, 22, 1, 1],
  [0, 127, 127, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 127, 127, 127, 127, 22, 22, 22, 22, 22, 22],
  [0, 148, 22, 22, 22, 22, 22, 22, 22, 22, 1],
  [0, 148, 22, 22, 22, 22, 22, 22, 22, 22, 22],
  [0, 148, 148, 22, 22, 22, 22, 22, 22, 22, 1]]
theorem small10 : ¬ counterexample 10 := exclude 10 tests10 (by native_decide)
-- Linear inequalities between the two triples of block sums.
def cert (a b c x y z : Nat) : Prop :=
  z ≤ y ∧ x + b ≤ a + z ∧ 2*y + 2*b ≤ a+c+2*x ∧ 2*y + 2*b ≤ a+c+2*z

instance (a b c x y z : Nat) : Decidable (cert a b c x y z) := by
  unfold cert; infer_instance

theorem bound (a b c x y z : Nat) (h : cert a b c x y z) :
    spread x y z ≤ spread a b c := by
  unfold cert at h
  unfold spread
  omega

theorem combine {a b c x y z A B C X Y Z : Nat} (r : Nat)
    (h : cert a b c x y z) (g : cert A B C X Y Z) :
    cert (a+A*r) (b+B*r) (c+C*r) (x+X*r) (y+Y*r) (z+Z*r) := by
  obtain ⟨h1,h2,h3,h4⟩ := g
  have e1 := Nat.mul_le_mul_right r h1
  have e2 := Nat.mul_le_mul_right r h2
  have e3 := Nat.mul_le_mul_right r h3
  have e4 := Nat.mul_le_mul_right r h4
  simp only [Nat.add_mul,Nat.mul_assoc] at e2 e3 e4
  unfold cert at *
  omega

def ok (p q : Word) := cert (cnt 0 p) (cnt 1 p) (cnt 2 p) (cnt 0 q) (cnt 1 q) (cnt 2 q)

def safe : Word → Word → Bool
  | [],[] => true
  | i::p,j::q => decide (cert (cnt 0 (i::p)) (cnt 1 (i::p)) (cnt 2 (i::p))
      (cnt 0 (j::q)) (cnt 1 (j::q)) (cnt 2 (j::q))) && safe p q
  | _,_ => false

theorem liftCert (p q : Word) (x : Input) (h : safe p q = true) (l : p.length = q.length)
    (hx : ordered x p.length) (b : Nat) (hb : 0 < p.length → b ≤ x p.length) :
    cert (excess p x 0 b) (excess p x 1 b) (excess p x 2 b)
      (excess q x 0 b) (excess q x 1 b) (excess q x 2 b) := by
  induction p generalizing q b with
  | nil =>
    cases q with
    | nil => simp [cert,excess,total,cnt]
    | cons => simp at l
  | cons i p ih =>
    cases q with
    | nil => simp at l
    | cons j q =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
      have t := ih q h.2 l ⟨fun k u v => hx.1 k u (by simp; omega),
        fun k u v => hx.2 k u (by simp; omega)⟩ (x (p.length+1)) (fun u => hx.2 _ u (by simp))
      have eb := hb (by simp)
      simp only [List.length_cons] at hx eb
      have hq : ordered x (q.length+1) := l ▸ hx
      have eq : b ≤ x (q.length+1) := l ▸ eb
      simp only [step i p x _ b hx eb,step j q x _ b hq eq,← l]
      exact combine _ t h.1

theorem twice (p : Word) (i : Letter) (x y : Input)
    (h : ∀ k, 1 ≤ k → k ≤ p.length → y k = 2 * x k) :
    total y i p = 2 * total x i p := by
  induction p with
  | nil => simp [total]
  | cons a p ih =>
    simp only [List.length_cons] at h
    simp only [total,ih (fun k u v => h k u (by omega)), h _ (by omega) (Nat.le_refl _)]
    split <;> omega

theorem keep (a : Letter) (p : Word) (i j : Letter) (h : reversal p i j) :
    reversal (a::p) i j := by
  obtain ⟨x,hx,hlt⟩ := h
  let y := fun k => if k ≤ p.length then 2*x k else 1
  have h2 (r : Letter) := twice p r x y (fun k _ v => if_pos v)
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro k u v
    unfold y
    split
    · have := hx.1 k u (by omega); omega
    · decide
  · intro k u v
    simp only [List.length_cons] at v
    have := hx.1 k u (by omega)
    simp only [y, if_pos (show k ≤ p.length by omega)]
    split
    · have := hx.2 k u (by omega); omega
    · omega
  · simp only [total,h2]
    have : y (p.length+1) = 1 := by exact if_neg (by omega)
    split <;> split <;> omega

def P : Word := [1,2,1,2,2,2,2,2,1,0,0]
def Q : Word := [2,1,2,0,1,2,1,0,2,1,0]

structure Pair (n : Nat) (p q : Word) : Prop where
  lp : p.length = n
  lq : q.length = n
  vp : valid p = true
  vq : valid q = true
  ne : p ≠ q
  ab : reversal p 0 1
  ac : reversal p 0 2
  bc : reversal p 1 2
  good : safe p q = true

theorem initial : Pair 11 P Q := by
  have h : ordered (fun _ => 1) P.length := ⟨fun _ _ _ => Nat.zero_lt_succ 0,fun _ _ _ => Nat.le_refl _⟩
  exact ⟨rfl,rfl,by decide,by decide,by decide,⟨_,h,by decide⟩,
    ⟨_,h,by decide⟩,⟨_,h,by decide⟩,by decide⟩

theorem validAdd (a : Letter) (p : Word) (h : valid p = true)
    (hz : p.contains 0 = true) (ho : p.contains 1 = true) : valid (a::p) = true := by
  simp [valid] at h
  have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  simp only [valid,canonical,List.contains_cons,Bool.and_eq_true,hz,ho]
  simp_all [or_assoc]

def ready (p : Word) := valid p = true ∧ p.contains 0 = true ∧ p.contains 1 = true
theorem readyAdd (a : Letter) {p : Word} (h : ready p) : ready (a::p) := by
  exact ⟨validAdd a p h.1 h.2.1 h.2.2,by simp only [List.contains_cons,h.2.1,Bool.or_true],
    by simp only [List.contains_cons,h.2.2,Bool.or_true]⟩

theorem extend {n : Nat} {p q : Word} (s : Pair n p q) (a b : Letter)
    (rp : ready p) (rq : ready q) (g : ok (a::p) (b::q)) :
    Pair (n+1) (a::p) (b::q) := by
  exact ⟨by simp [s.lp],by simp [s.lq],(readyAdd a rp).1,(readyAdd b rq).1,
    fun h => s.ne (List.cons.inj h).2, keep _ _ _ _ s.ab, keep _ _ _ _ s.ac,
    keep _ _ _ _ s.bc, by simp only [safe,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨g,s.good⟩⟩


def cycleOK (p q : Word) : Prop :=
  cnt 1 p ≤ cnt 0 p + 1 ∧ 2*cnt 1 p + 2 ≤ cnt 0 p + cnt 2 p ∧
  cnt 1 q = cnt 0 q + 1 ∧ cnt 2 q = cnt 0 q + 1

theorem cycle_step (p q : Word) (h : cycleOK p q) :
    ok (0::p) (0::q) ∧ ok (2::0::p) (1::0::q) ∧
    ok (2::2::0::p) (2::1::0::q) ∧ cycleOK (2::2::0::p) (2::1::0::q) := by
  simp [cycleOK,ok,cert,cnt,total] at *
  omega

def cyclePair (n : Nat) := ∃ p q, Pair n p q ∧ ready p ∧ ready q ∧ cycleOK p q

theorem cycles (k : Nat) : cyclePair (11+3*k) := by
  induction k with
  | zero =>
    refine ⟨P,Q,initial,?_,?_,?_⟩
    · unfold ready; decide
    · unfold ready; decide
    · unfold cycleOK; decide
  | succ k ih =>
    obtain ⟨p,q,s,r,t,h⟩ := ih
    obtain ⟨h1,h2,h3,h4⟩ := cycle_step p q h
    have s1 := extend s 0 0 r t h1
    have s2 := extend s1 2 1 (readyAdd _ r) (readyAdd _ t) h2
    have s3 := extend s2 2 2 (readyAdd _ (readyAdd _ r)) (readyAdd _ (readyAdd _ t)) h3
    rw [show 11+3*(k+1) = 11+3*k+1+1+1 by omega]
    exact ⟨_,_,s3,readyAdd _ (readyAdd _ (readyAdd _ r)),
      readyAdd _ (readyAdd _ (readyAdd _ t)),h4⟩

theorem finish {n : Nat} {p q : Word} (s : Pair n p q) : counterexample n := by
  refine ⟨p,q,s.lp,s.lq,s.vp,s.vq,s.ne,s.ab,s.ac,s.bc,?_⟩
  intro x hx
  have t := liftCert p q x s.good (s.lp.trans s.lq.symm) (s.lp.symm ▸ hx) 0
    (fun _ => Nat.zero_le _)
  simp only [excess,Nat.mul_zero,Nat.sub_zero] at t
  exact bound _ _ _ _ _ _ t

theorem upper (n : Nat) (hn : 11 ≤ n) : counterexample n := by
  let k := (n-11)/3
  obtain ⟨p,q,s,r,t,h⟩ := cycles k
  obtain ⟨h1,h2,_,_⟩ := cycle_step p q h
  have s1 := extend s 0 0 r t h1
  have s2 := extend s1 2 1 (readyAdd _ r) (readyAdd _ t) h2
  have : n = 11+3*k ∨ n = 11+3*k+1 ∨ n = 11+3*k+1+1 := by unfold k; omega
  rcases this with e|e|e
  · exact e.symm ▸ finish s
  · exact e.symm ▸ finish s1
  · exact e.symm ▸ finish s2
#print axioms upper


theorem threshold (n : Nat) : counterexample n ↔ 11 ≤ n := by
  refine ⟨fun h => ?_,upper n⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h'
  · exact False.elim (small0 h)
  · exact False.elim (small1 h)
  · exact False.elim (small2 h)
  · exact False.elim (small3 h)
  · exact False.elim (small4 h)
  · exact False.elim (small5 h)
  · exact False.elim (small6 h)
  · exact False.elim (small7 h)
  · exact False.elim (small8 h)
  · exact False.elim (small9 h)
  · exact False.elim (small10 h)
  · exact h'

#print axioms threshold
end ThreeWay
