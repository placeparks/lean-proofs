import Climb.Pointwise
import Climb.LossCount
import Climb.Cylinders

/-!
Finite stopped classes for §§6–7 of Pointwise bounds for Collatz deadline losses.
We index a potential stop by d = t-1. The first test is at t=1, never t=0.
The paths start at 2n-1 and 2n. The input that varies is the parent n.
-/
namespace Stopped
open Pointwise

def upper (L n d : Nat) : Bool :=
  let p := oddCount (2*n-1) (d+1)
  let q := oddCount (2*n) (d+1)
  decide (p = q + L ∧ 2*(p+q) ≤ 2*(d+1)+L ∧ 2*(d+1) ≤ 2*(p+q)+L)

def inside (L n d : Nat) : Bool :=
  let p := oddCount (2*n-1) (d+1)
  let q := oddCount (2*n) (d+1)
  decide (q < p ∧ p < q + L)

-- Requiring every earlier gap to lie strictly between 0 and L rejects
-- any later crossing after either boundary was already reached.
def good (L n d : Nat) : Bool :=
  upper L n d && (List.range d).all (inside L n)

theorem good_iff (L n d : Nat) :
    good L n d = true ↔
      upper L n d = true ∧ ∀ k < d, inside L n k = true := by
  simp [good, List.all_eq_true]

-- These are p - t/2 ≥ L/4 and q - t/2 ≤ -L/4, with t=d+1.
theorem count_separation {L n d : Nat} (hit : good L n d = true) :
    2*(d+1) + L ≤ 4 * oddCount (2*n-1) (d+1) ∧
    4 * oddCount (2*n) (d+1) + L ≤ 2*(d+1) := by
  have h := ((good_iff _ _ _).mp hit).1
  simp only [upper, decide_eq_true_eq] at h
  omega

theorem first_unique {L n d e : Nat} (hd : good L n d = true)
    (he : good L n e = true) : d = e := by
  have conflict (k : Nat) (a : upper L n k = true) (b : inside L n k = true) :
      False := by
    simp only [upper, inside, decide_eq_true_eq] at a b
    omega
  rw [good_iff] at hd he
  by_cases lt : d < e
  · exact (conflict d hd.1 (he.2 _ lt)).elim
  by_cases gt : e < d
  · exact (conflict e he.1 (hd.2 _ gt)).elim
  omega

-- Adding a multiple of 2^d to the parent fixes the first d+1 parities
-- on both arms, including the event of a first good stop at this depth.
theorem good_shift (L n d i : Nat) (pos : 0 < n) :
    good L (n+2^d*i) d = good L n d := by
  have counts (k : Nat) (le : k ≤ d) :
      oddCount (2*(n+2^d*i)-1) (k+1) = oddCount (2*n-1) (k+1) ∧
      oddCount (2*(n+2^d*i)) (k+1) = oddCount (2*n) (k+1) := by
    obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 le
    have shift : 2*(n+2^d*i) = 2*n + 2^(k+1)*(m*i) := by
      rw [Nat.mul_add, hm, Nat.pow_succ, Nat.mul_comm (2^k) 2]
      simp only [Nat.mul_assoc]
    rw [show 2*(n+2^d*i)-1 = 2*n-1+2^(k+1)*(m*i) by omega, shift]
    exact ⟨(prefix_shift _ _ _).1, (prefix_shift _ _ _).1⟩
  have up : upper L (n+2^d*i) d = upper L n d := by
    obtain ⟨a,b⟩ := counts d (Nat.le_refl _)
    simp only [upper, a, b]
  have inner (k : Nat) (lt : k < d) :
      inside L (n+2^d*i) k = inside L n k := by
    obtain ⟨a,b⟩ := counts k (by omega)
    simp only [inside, a, b]
  apply Bool.eq_iff_iff.mpr
  rw [good_iff, good_iff, up]
  exact and_congr_right fun _ => forall_congr' fun k =>
    forall_congr' fun lt => by rw [inner k lt]

structure Cut where
  rows : List (List Nat)
  rest : List Nat

def combine (a b : Cut) : Cut :=
  ⟨a.rows ++ b.rows, a.rest ++ b.rest⟩

theorem combine_perm (a b : Cut) :
    ((combine a b).rows.flatten ++ (combine a b).rest).Perm
      ((a.rows.flatten ++ a.rest) ++ (b.rows.flatten ++ b.rest)) := by
  simp only [combine, List.flatten_append, List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

open Cylinders

-- w digits stay unexposed even at the cutoff. Fuel counts further splits.
def scan (L w : Nat) : Nat → Nat → Nat → Cut
  | 0, b, d =>
      if good L b d then ⟨[row b (2^d) w], []⟩ else ⟨[], row b (2^d) w⟩
  | f+1, b, d =>
      if good L b d then ⟨[row b (2^d) (w+(f+1))], []⟩
      else combine (scan L w f b (d+1)) (scan L w f (b+2^d) (d+1))

structure Correct (L w f b d : Nat) (c : Cut) : Prop where
  perm : (c.rows.flatten ++ c.rest).Perm (row b (2^d) (w+f))
  shape : ∀ a ∈ c.rows, ∃ k s, d ≤ k ∧ k ≤ d+f ∧
      a = row s (2^k) (d+w+f-k) ∧ ∀ n ∈ a, good L n k = true
  missed : ∀ n ∈ c.rest, ∀ k, d ≤ k → k ≤ d+f → good L n k = false

theorem constant_on_row (L b d bits n : Nat) (pos : 0 < b)
    (mem : n ∈ row b (2^d) bits) : good L n d = good L b d := by
  obtain ⟨i, _, rfl⟩ := mem_row.mp mem
  exact good_shift _ _ _ _ pos

private theorem accept {L w f b d : Nat} (pos : 0 < b) (ok : good L b d = true) :
    Correct L w f b d ⟨[row b (2^d) (w+f)], []⟩ := by
  constructor
  · simp
  · intro a ha
    obtain rfl : a = row b (2^d) (w+f) := by simpa using ha
    refine ⟨d, b, by omega, by omega, by rw [show d+w+f-d = w+f by omega], ?_⟩
    exact fun n hn => (constant_on_row _ _ _ _ _ pos hn).trans ok
  · simp

theorem scan_correct (L w f b d : Nat) (pos : 0 < b) :
    Correct L w f b d (scan L w f b d) := by
  induction f generalizing b d with
  | zero =>
    rw [scan]
    split
    · exact accept pos (by assumption)
    · next no =>
      constructor
      · simp
      · simp
      · intro n hn k lo hi
        have e : k = d := by omega
        subst k
        rw [constant_on_row L b d w n pos hn]
        exact Bool.eq_false_iff.mpr no
  | succ f ih =>
    rw [scan]
    split
    · exact accept pos (by assumption)
    · next no =>
      let a := scan L w f b (d+1)
      let c := scan L w f (b+2^d) (d+1)
      have left := ih b (d+1) pos
      have right := ih (b+2^d) (d+1) (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _))
      have perm : ((combine a c).rows.flatten ++ (combine a c).rest).Perm
          (row b (2^d) (w+(f+1))) := by
        refine (combine_perm a c).trans ((left.perm.append right.perm).trans ?_)
        rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, ← Nat.add_assoc w f 1]
        exact split_row _ _ _
      refine ⟨perm, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hl | hr
        · obtain ⟨k,s,lo,hi,e,h⟩ := left.shape r hl
          exact ⟨k,s,by omega,by omega,by rw [e, show d+1+w+f-k = d+w+(f+1)-k by omega],h⟩
        · obtain ⟨k,s,lo,hi,e,h⟩ := right.shape r hr
          exact ⟨k,s,by omega,by omega,by rw [e, show d+1+w+f-k = d+w+(f+1)-k by omega],h⟩
      · intro n hn k lo hi
        by_cases eq : k = d
        · subst k
          have mem := perm.mem_iff.mp (List.mem_append_right _ hn)
          rw [constant_on_row _ _ _ _ _ pos mem]
          exact Bool.eq_false_iff.mpr no
        rcases List.mem_append.mp hn with hl | hr
        · exact left.missed n hl k (by omega) (by omega)
        · exact right.missed n hr k (by omega) (by omega)


-- Level j is (2^j,2^(j+1)]. We inspect positive times through f+1,
-- where f ≤ j. In the paper f = m-1.
def parents (j : Nat) := row (2^j+1) 1 j

theorem mem_parents {j n : Nat} :
    n ∈ parents j ↔ 2^j < n ∧ n ≤ 2^(j+1) := by
  unfold parents
  rw [mem_row, Nat.pow_succ]
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨n-(2^j+1), by omega, by omega⟩

def stopped (L j f : Nat) := scan L (j-f) f (2^j+1) 0

theorem partition (L j f : Nat) (limit : f ≤ j) :
    ((stopped L j f).rows.flatten ++ (stopped L j f).rest).Perm (parents j) := by
  have h := (scan_correct L (j-f) f (2^j+1) 0 (Nat.succ_pos _)).perm
  simpa [Nat.sub_add_cancel limit, parents, stopped] using h

theorem no_duplicates (L j f : Nat) (limit : f ≤ j) :
    ((stopped L j f).rows.flatten ++ (stopped L j f).rest).Nodup := by
  exact (partition L j f limit).symm.nodup (row_nodup _ _ _ (by decide))

theorem selected_row {L j f : Nat} (limit : f ≤ j) {a : List Nat}
    (ha : a ∈ (stopped L j f).rows) :
    ∃ k s, k ≤ f ∧ a = row s (2^k) (j-k) ∧
      a.length = 2^(j-k) ∧ ∀ n ∈ a, good L n k = true := by
  obtain ⟨k,s,_,hi,e,g⟩ := (scan_correct L (j-f) f (2^j+1) 0 (Nat.succ_pos _)).shape a ha
  rw [show 0+(j-f)+f-k = j-k by omega] at e
  exact ⟨k,s,by omega,e,by rw [e,row_length],g⟩

theorem selected_iff (L j f n : Nat) (limit : f ≤ j) :
    n ∈ (stopped L j f).rows.flatten ↔
    n ∈ parents j ∧ ∃ k ≤ f, good L n k = true := by
  have perm := partition L j f limit
  constructor
  · intro h
    refine ⟨perm.mem_iff.mp (List.mem_append_left _ h),?_⟩
    obtain ⟨a,ha,hn⟩ := List.mem_flatten.mp h
    obtain ⟨k,_,hi,_,_,g⟩ := selected_row limit ha
    exact ⟨k,hi,g n hn⟩
  · rintro ⟨mem,k,hi,hk⟩
    rcases List.mem_append.mp (perm.mem_iff.mpr mem) with h | h
    · exact h
    · have bad := (scan_correct L (j-f) f (2^j+1) 0 (Nat.succ_pos _)).missed
        n h k (Nat.zero_le _) (by omega)
      rw [hk] at bad
      contradiction

def child (deadline n : Nat) := test (2*n-1) deadline
def parent (deadline n : Nat) := test n deadline

-- The two analytic inputs are explicit. No partition hypothesis remains.
theorem level_loss (L j f A B a b p q : Nat) (limit : f ≤ j)
    (mass : a * 2^j ≤ b * (stopped L j f).rows.flatten.length)
    (gap : ∀ r ∈ (stopped L j f).rows,
      p*r.length + q*r.countP (child B) ≤ q*r.countP (parent A)) :
    (a*p) * 2^j ≤ (b*q) * (parents j).countP (LossCount.loss (parent A) (child B)) := by
  have size : (parents j).length = 2^j := row_length _ _ _
  rw [← size] at mass ⊢
  exact LossCount.loss_bound (parent A) (child B) _ _ _ (partition L j f limit)
    a b p q mass gap

-- The only selected row consists of the eight even parents. Eight parent
-- passes and five child passes force at least three losses in the full level.
theorem level_four_lower :
    3 ≤ (parents 4).countP (LossCount.loss (parent 19) (child 24)) := by
  have h := level_loss 2 4 3 19 24 1 2 3 8 (by decide) (by decide +kernel) (by
    have rows : (stopped 2 4 3).rows = [[18,20,22,24,26,28,30,32]] := by decide +kernel
    intro r hr
    rw [rows, List.mem_singleton] at hr
    subst r
    decide +kernel)
  omega

-- A small check with stops at two different depths, t=6 and t=3.
theorem two_depths :
    (stopped 3 7 6).rows = [row 138 32 2, row 132 4 5] := by
  decide +kernel

#print axioms count_separation
#print axioms first_unique
#print axioms good_shift
#print axioms partition
#print axioms no_duplicates
#print axioms selected_row
#print axioms selected_iff
#print axioms level_loss
#print axioms level_four_lower
#print axioms two_depths

end Stopped
