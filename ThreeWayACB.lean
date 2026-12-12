import ThreeWayReal

/- Supplement to ThreeWay.lean. Starting from the same eleven items, Hannan
   Shoukat proposed ACB after comparing the changes in U and V from adding
   B or C second. Codex suggested the one-of-each constraint and wrote this
   formalization. Words are stored in reverse order, with A/X = 0, B/Y = 1,
   C/Z = 2. The bounds 4 and 1 apply to item counts, not arbitrary weights. -/
namespace ThreeWay.ACB

-- The state after k complete triples. Round 0 is the original example.
def left : Nat → Word
  | 0 => P
  | k+1 => 1 :: 2 :: 0 :: left k

def right : Nat → Word
  | 0 => Q
  | k+1 => 2 :: 1 :: 0 :: right k

def counts (p : Word) (a b c : Nat) : Prop :=
  cnt 0 p = a ∧ cnt 1 p = b ∧ cnt 2 p = c

structure Round (k : Nat) (p q : Word) : Prop where
  pair : Pair (11 + 3*k) p q
  rp : ready p
  rq : ready q
  abc : counts p (k+2) (k+3) (k+6)
  xyz : counts q (k+3) (k+4) (k+4)

-- The same four linear inequalities must hold after A, after AC, and after ACB.
theorem next {k : Nat} {p q : Word} (s : Round k p q) :
    Pair (11 + 3*k + 1) (0::p) (0::q) ∧
    Pair (11 + 3*k + 2) (2::0::p) (1::0::q) ∧
    Round (k+1) (1::2::0::p) (2::1::0::q) := by
  have hp := s.abc
  have hq := s.xyz
  have check : ok (0::p) (0::q) ∧ ok (2::0::p) (1::0::q) ∧
      ok (1::2::0::p) (2::1::0::q) := by
    simp [counts, ok, cert, cnt, total] at hp hq ⊢
    omega
  have a := extend s.pair 0 0 s.rp s.rq check.1
  have ac := extend a 2 1 (readyAdd _ s.rp) (readyAdd _ s.rq) check.2.1
  have acb := extend ac 1 2 (readyAdd _ (readyAdd _ s.rp))
    (readyAdd _ (readyAdd _ s.rq)) check.2.2
  refine ⟨a, ac, ?_, readyAdd _ (readyAdd _ (readyAdd _ s.rp)),
    readyAdd _ (readyAdd _ (readyAdd _ s.rq)), ?_, ?_⟩
  · rw [show 11 + 3*(k+1) = 11 + 3*k + 1 + 1 + 1 by omega]
    exact acb
  · simp [counts, cnt, total] at hp ⊢
    omega
  · simp [counts, cnt, total] at hq ⊢
    omega

theorem rounds (k : Nat) : Round k (left k) (right k) := by
  induction k with
  | zero =>
    refine ⟨initial, ?_, ?_, ?_, ?_⟩
    · unfold ready; decide
    · unfold ready; decide
    · unfold counts; decide
    · unfold counts; decide
  | succ k ih => exact (next ih).2.2

-- Take r more letters after k complete triples, where 0 ≤ r < 3.
def original (k r : Nat) : Word :=
  match r with
  | 0 => left k
  | 1 => 0 :: left k
  | _ => 2 :: 0 :: left k

def competitor (k r : Nat) : Word :=
  match r with
  | 0 => right k
  | 1 => 0 :: right k
  | _ => 1 :: 0 :: right k

-- With all weights equal to one, J is the largest group size minus the smallest.
theorem prefixCounts (k r : Nat) (hr : r < 3) :
    Pair (11 + 3*k + r) (original k r) (competitor k r) ∧
    J (original k r) (fun _ => 1) = (if r = 1 then 3 else 4) ∧
    J (competitor k r) (fun _ => 1) = (if r = 1 then 0 else 1) := by
  have s := rounds k
  have hp := s.abc
  have hq := s.xyz
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with h|h|h <;> subst r
  · refine ⟨s.pair, ?_⟩
    simp [counts, cnt, original, competitor, J, spread] at hp hq ⊢
    omega
  · refine ⟨(next s).1, ?_⟩
    simp [counts, cnt, original, competitor, J, spread, total] at hp hq ⊢
    omega
  · refine ⟨(next s).2.1, ?_⟩
    simp [counts, cnt, original, competitor, J, spread, total] at hp hq ⊢
    omega

-- Attach the domination conclusion to these particular words at every length.
theorem allSizes (n : Nat) (hn : 11 ≤ n) :
    let p := original ((n-11)/3) ((n-11)%3)
    let q := competitor ((n-11)/3) ((n-11)%3)
    Pair n p q ∧ J p (fun _ => 1) ≤ 4 ∧ J q (fun _ => 1) ≤ 1 ∧
    (∀ x, ordered x n → J q x ≤ J p x) ∧
    realRev p 0 1 ∧ realRev p 0 2 ∧ realRev p 1 2 ∧
    (∀ x, realOrdered x n → ¬ strict (J p) (J q) x) := by
  let k := (n-11)/3
  let r := (n-11)%3
  let p := original k r
  let q := competitor k r
  obtain ⟨s,hp,hq⟩ := prefixCounts k r (by unfold r; omega)
  rw [show 11 + 3*k + r = n by unfold k r; omega] at s
  have dom : ∀ x, ordered x n → J q x ≤ J p x := by
    intro x hx
    have t := liftCert p q x s.good (s.lp.trans s.lq.symm) (s.lp.symm ▸ hx) 0
      (fun _ => Nat.zero_le _)
    simp only [excess,Nat.mul_zero,Nat.sub_zero] at t
    exact bound _ _ _ _ _ _ t
  refine ⟨s, ?_, ?_, dom, (equivRev _ _ _).mpr s.ab, (equivRev _ _ _).mpr s.ac,
    (equivRev _ _ _).mpr s.bc, (equivDom n p q).mpr dom⟩
  · change J (original k r) (fun _ => 1) ≤ 4
    rw [hp]
    split <;> decide
  · change J (competitor k r) (fun _ => 1) ≤ 1
    rw [hq]
    split <;> decide

#print axioms prefixCounts
#print axioms allSizes
end ThreeWay.ACB
