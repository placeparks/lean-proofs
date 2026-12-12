import Climb.Pointwise

/-!
The finite congruence underlying a wait in §6. Shared parity for l steps
is exactly equality modulo 2^l. If the two states depend affinely on the
remaining bits, a gcd bounds the number of low-bit words giving such a wait.
This file counts words. It does not assume a law for the mixed signs.
-/
namespace Shared

open Pointwise

def same (x y : Nat) : Nat → Bool
  | 0 => true
  | k+1 => same x y k && (orbit x k % 2 == orbit y k % 2)

private theorem parity (x k : Nat) :
    orbit x k % 2 = (orbit (x % 2^k) k + x / 2^k) % 2 := by
  have odd (p : Nat) : 3^p % 2 = 1 := by
    induction p with
    | zero => rfl
    | succ p h => rw [Nat.pow_succ]; omega
  have h := (prefix_shift (x % 2^k) k (x / 2^k)).2
  rw [Nat.mod_add_div] at h
  rw [h, Nat.add_mod, Nat.mul_mod, odd, Nat.one_mul, ← Nat.add_mod]
  omega

theorem same_iff (x y k : Nat) :
    same x y k = true ↔ x % (2^k) = y % (2^k) := by
  induction k with
  | zero => simp [same]; omega
  | succ k ih =>
    rw [same, Bool.and_eq_true, beq_iff_eq, ih, parity x, parity y, Nat.pow_succ]
    constructor
    · rintro ⟨h, par⟩
      rw [h] at par
      have e : x / 2^k % 2 = y / 2^k % 2 := by omega
      rw [Nat.mod_mul, Nat.mod_mul (x := y), h, e]
    · intro h
      have low := congrArg (fun z => z % 2^k) h
      have high := congrArg (fun z => z / 2^k) h
      simp only [Nat.mod_mul_right_mod] at low
      simp only [Nat.mod_mul_right_div_self] at high
      rw [low]
      exact ⟨rfl, by omega⟩

private theorem dvd_difference {m x y : Nat} (h : x % m = y % m) : m ∣ x-y := by
  have hx := Nat.mod_add_div x m
  have hy := Nat.mod_add_div y m
  exact ⟨x/m-y/m, by rw [Nat.mul_sub]; omega⟩

-- Two solutions must be separated by at least m/g, where g=gcd(A-B,m).
private theorem spacing {m a b A B i j : Nat} (pos : 0 < m) (lt : i < j)
    (hi : (a+A*i) % m = (b+B*i) % m) (hj : (a+A*j) % m = (b+B*j) % m) :
    m + (A-B).gcd m * i ≤ (A-B).gcd m * j := by
  have paired : ((a+A*j)+(b+B*i)) % m = ((b+B*j)+(a+A*i)) % m := by
    rw [Nat.add_mod, Nat.add_mod (a := b+B*j), hj, hi]
  have diff : m ∣ (A-B)*(j-i) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub,
      show A*j-A*i-(B*j-B*i) = (a+A*j)+(b+B*i)-((b+B*j)+(a+A*i)) by
        have hA := Nat.mul_le_mul_left A (Nat.le_of_lt lt)
        have hB := Nat.mul_le_mul_left B (Nat.le_of_lt lt)
        omega]
    exact dvd_difference paired
  have div := Nat.dvd_gcd diff (Nat.dvd_mul_right m (j-i))
  rw [Nat.gcd_mul_right] at div
  have gpos := Nat.gcd_pos_of_pos_right (A-B) pos
  have bound := Nat.le_of_dvd (Nat.mul_pos gpos (Nat.sub_pos_of_lt lt)) div
  rw [Nat.mul_sub] at bound
  omega

-- Put the larger slope first for a useful bound. In the opposite order
-- Nat subtraction truncates, giving only the trivial upper bound 2^l.
private theorem packed {g m : Nat} (gp : 0 < g)
    {i : Nat} {xs : List Nat} (below : ∀ x ∈ i::xs, x < m)
    (gaps : (i::xs).Pairwise (fun x y => m + g*x ≤ g*y)) :
    g*i + xs.length*m < g*m := by
  induction xs generalizing i with
  | nil =>
    simpa using Nat.mul_lt_mul_of_pos_left (below i (by simp)) gp
  | cons j xs ih =>
    obtain ⟨next, rest⟩ := List.pairwise_cons.mp gaps
    have first := next j (by simp)
    have h := ih (i := j) (fun x hx => below x (List.mem_cons_of_mem _ hx)) rest
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem shared_count (a b A B l : Nat) :
    ((List.range (2^l)).filter (fun i => same (a+A*i) (b+B*i) l)).length ≤
      (A-B).gcd (2^l) := by
  let m := 2^l
  have mp : 0 < m := Nat.pow_pos (by decide)
  let g := (A-B).gcd m
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ mp
  let test := fun i => same (a+A*i) (b+B*i) l
  let xs := (List.range m).filter test
  have below : ∀ x ∈ xs, x < m :=
    fun x h => List.mem_range.mp (List.mem_filter.mp h).1
  have gaps : xs.Pairwise (fun i j => m + g*i ≤ g*j) := by
    apply (List.pairwise_lt_range.filter test).imp_of_mem
    intro i j hi hj hlt
    exact spacing mp hlt ((same_iff _ _ _).mp (List.mem_filter.mp hi).2)
      ((same_iff _ _ _).mp (List.mem_filter.mp hj).2)
  change xs.length ≤ g
  revert below gaps
  generalize xs = ys
  intro below gaps
  cases ys with
  | nil => simp
  | cons i rest =>
    have h := packed gp below gaps
    have hlt := Nat.lt_of_mul_lt_mul_right (show rest.length*m < g*m by omega)
    exact Nat.succ_le_of_lt hlt

-- Extend a fixed prefix of length t by l fresh bits. On a positive
-- odd-count gap d, factor 3^d - 1 as 2^v times an odd w.
def waits (y t l : Nat) : List Nat :=
  (List.range (2^l)).filter fun i =>
    same (orbit (y+2^t*i) t) (orbit (y+1+2^t*i) t) l

theorem prefix_wait {y t d v w : Nat} (l : Nat)
    (gap : oddCount y t = oddCount (y+1) t + d)
    (factor : 3^d-1 = 2^v*w) (odd : w%2 = 1) :
    (waits y t l).length ≤ min (2^l) (2^v) := by
  have eq : waits y t l =
      (List.range (2^l)).filter (fun i =>
        same (orbit y t + 3^(oddCount y t)*i)
          (orbit (y+1) t + 3^(oddCount (y+1) t)*i) l) := by
    simp only [waits, (prefix_shift _ _ _).2]
  rw [eq]
  apply Nat.le_trans (shared_count _ _ _ _ _)
  let q := oddCount (y+1) t
  have diff : 3^(oddCount y t) - 3^q = (2^v)*(w*3^q) := by
    rw [gap, Nat.pow_add, Nat.mul_comm (3^q), ← Nat.mul_assoc, ← factor,
        Nat.sub_mul, Nat.one_mul]
  have powOdd : (3^q)%2 = 1 := by
    induction q with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ]; omega
  have coprime : (2^l).gcd (w*3^q) = 1 := by
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_right_of_gcd_eq_one
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_mod, powOdd, odd]
    rfl
  change (3^(oddCount y t) - 3^q).gcd (2^l) ≤ _
  rw [diff, Nat.gcd_comm, Nat.gcd_mul_left_right_of_gcd_eq_one coprime]
  exact Nat.le_min.mpr
    ⟨Nat.le_of_dvd (Nat.pow_pos (by decide)) (Nat.gcd_dvd_left _ _),
     Nat.le_of_dvd (Nat.pow_pos (by decide)) (Nat.gcd_dvd_right _ _)⟩

#print axioms same_iff
#print axioms shared_count
#print axioms prefix_wait
end Shared
