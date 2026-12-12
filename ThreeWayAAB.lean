import ThreeWayACB

/- Hannan Shoukat proposed AAB followed by repeated ACB to bound the group
   size gap from item 12 onward. OpenAI Codex supplied the proof and Lean code.
   The first eleven assignments are ThreeWay.P and ThreeWay.Q. -/
namespace ThreeWay.AAB

-- Moving weight w from C to A preserves the four inequalities.
-- Only the bound involving A - B gets looser. The sum A + C is unchanged.
theorem moveToA {a b c x y z w : Nat} (h : cert a b (c+w) x y z) :
    cert (a+w) b c x y z := by
  unfold cert at *
  omega

-- k counts items beyond item 12. Words store the most recent letter first.
-- At 12 append A/X. The next three letters are ABA/YZX, then CBA/YZX
-- forever. Read from item 12 this is AAB | ACB | ACB ... versus XYZ | XYZ ...
def nextP (k : Nat) : Letter :=
  if k = 0 then 0 else if k%3 = 0 then 2 else if k%3 = 1 then 1 else 0

def nextQ (k : Nat) : Letter :=
  if k%3 = 0 then 1 else if k%3 = 1 then 2 else 0

def original : Nat → Word
  | 0 => 0 :: P
  | k+1 => nextP k :: original k

def competitor : Nat → Word
  | 0 => 0 :: Q
  | k+1 => nextQ k :: competitor k

theorem counts (k : Nat) :
    ACB.counts (original k) ((if k = 0 then 3 else 4) + k/3)
      (3 + (k+1)/3) (6 + (k-1)/3) ∧
    ACB.counts (competitor k) (4 + k/3) (4 + (k+2)/3) (4 + (k+1)/3) := by
  induction k with
  | zero => unfold ACB.counts; decide
  | succ k ih =>
    by_cases h : k = 0
    · subst k; unfold ACB.counts; decide
    have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
    rcases cases with e|e|e <;>
      simp [ACB.counts, cnt, original, competitor, total, nextP, nextQ, h, e] at ih ⊢ <;>
      omega

-- These are exact item-count spreads, not bounds on weighted sums.
theorem prefixChecks (k : Nat) :
    ok (original k) (competitor k) ∧
    J (original k) (fun _ => 1) = (if k = 0 ∨ k%3 = 1 then 3 else 2) ∧
    J (competitor k) (fun _ => 1) = (if k%3 = 0 then 0 else 1) := by
  have t := counts k
  unfold ACB.counts cnt at t
  unfold ok cert cnt J
  by_cases h : k = 0
  · subst k; decide
  -- B ≤ A ≤ C and X ≤ Z ≤ Y, so both spreads have known endpoints.
  have leftGap (a b c : Nat) (ba : b ≤ a) (ac : a ≤ c) : spread a b c = c-b := by
    unfold spread
    rw [Nat.max_eq_right (Nat.le_trans ba ac), Nat.max_eq_right ac,
        Nat.min_eq_left (Nat.le_trans ba ac), Nat.min_eq_right ba]
  have rightGap (x y z : Nat) (xz : x ≤ z) (zy : z ≤ y) : spread x y z = y-x := by
    unfold spread
    rw [Nat.max_eq_left zy, Nat.max_eq_right (Nat.le_trans xz zy),
        Nat.min_eq_right zy, Nat.min_eq_left xz]
  simp only [if_neg h] at t
  rw [leftGap _ _ _ (by omega) (by omega), rightGap _ _ _ (by omega) (by omega)]
  have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases cases with e|e|e <;> simp [h,e] <;> omega

theorem pairs (k : Nat) : Pair (12+k) (original k) (competitor k) ∧
    ready (original k) ∧ ready (competitor k) := by
  induction k with
  | zero =>
    exact ⟨(ACB.prefixCounts 0 1 (by decide)).1,
      by unfold ready; decide, by unfold ready; decide⟩
  | succ k ih =>
    obtain ⟨s,r,t⟩ := ih
    exact ⟨extend s (nextP k) (nextQ k) r t (prefixChecks (k+1)).1,
      readyAdd _ r, readyAdd _ t⟩

theorem allSizes (n : Nat) (hn : 12 ≤ n) :
    let p := original (n-12)
    let q := competitor (n-12)
    Pair n p q ∧ J p (fun _ => 1) ≤ 3 ∧ J q (fun _ => 1) ≤ 1 ∧
    (∀ x, ordered x n → J q x ≤ J p x) ∧
    realRev p 0 1 ∧ realRev p 0 2 ∧ realRev p 1 2 ∧
    (∀ x, realOrdered x n → ¬ strict (J p) (J q) x) := by
  let p := original (n-12)
  let q := competitor (n-12)
  have s := (pairs (n-12)).1
  rw [show 12+(n-12) = n by omega] at s
  obtain ⟨_,hp,hq⟩ := prefixChecks (n-12)
  have dom : ∀ x, ordered x n → J q x ≤ J p x := by
    intro x hx
    have t := liftCert p q x s.good (s.lp.trans s.lq.symm) (s.lp.symm ▸ hx) 0
      (fun _ => Nat.zero_le _)
    simp only [excess,Nat.mul_zero,Nat.sub_zero] at t
    exact bound _ _ _ _ _ _ t
  refine ⟨s, ?_, ?_, dom, (equivRev _ _ _).mpr s.ab, (equivRev _ _ _).mpr s.ac,
    (equivRev _ _ _).mpr s.bc, (equivDom n p q).mpr dom⟩
  · change J (original (n-12)) (fun _ => 1) ≤ 3
    rw [hp]
    split <;> decide
  · change J (competitor (n-12)) (fun _ => 1) ≤ 1
    rw [hq]
    split <;> decide

-- For this fixed eleven-item seed, even the best choices for the next
-- one or two items cannot give a group-size gap below three.
theorem sharp :
    (∀ i : Letter, 3 ≤ J (i::P) (fun _ => 1)) ∧
    (∀ i j : Letter, 3 ≤ J (j::i::P) (fun _ => 1)) := by decide

#print axioms moveToA
#print axioms prefixChecks
#print axioms allSizes
#print axioms sharp
end ThreeWay.AAB
