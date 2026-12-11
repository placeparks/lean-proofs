import Std

namespace PrimeSignature

private theorem bezout (a b : Nat) :
    ∃ x y : Int, (a : Int)*x + (b : Int)*y = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x,y,h⟩ := ih
    refine ⟨y - (b/a : Nat)*x, x, ?_⟩
    rw [Nat.gcd_rec, ← h]
    have e : (b : Int) = (↑(b%a) : Int) + (a : Int)*↑(b/a) := by
      exact_mod_cast (Nat.mod_add_div b a).symm
    have h' := congrArg (fun z : Int => z*x) e
    dsimp only at h'
    rw [Int.add_mul, Int.mul_assoc] at h'
    rw [Int.mul_sub]
    omega

-- Hit a prescribed residue within one full period.
theorem hit (p d q : Nat) (hp : 0 < p) (h : Nat.gcd d p = 1) :
    ∃ j < p, p ∣ q + j*d := by
  obtain ⟨x,y,hxy⟩ := bezout d p
  rw [h] at hxy
  let z := -(q : Int)*x
  have hz := Int.emod_nonneg z (show (p : Int) ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos z (show (0 : Int) < p by omega)
  refine ⟨(z % p).toNat, by omega, Int.ofNat_dvd.mp ?_⟩
  rw [Int.ofNat_add, Int.ofNat_mul, Int.toNat_of_nonneg hz, Int.emod_def]
  refine ⟨(q : Int)*y - z / p * d, ?_⟩
  have e := congrArg (fun w : Int => (q : Int)*w) hxy
  dsimp only at e
  rw [Int.mul_add, Int.ofNat_one, Int.mul_one, Int.mul_left_comm (q : Int) (p : Int),
    Int.mul_comm (d : Int) x, ← Int.mul_assoc (q : Int) x] at e
  unfold z
  rw [Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_sub, Int.mul_assoc (p : Int)]
  omega

-- For a squarefree run starting at p*q, a multiple of p² is forbidden.
theorem length_bound (p q d n : Nat) (hp : 0 < p) (h : Nat.gcd d p = 1)
    (free : ∀ i < n, ¬ p*p ∣ p*q + i*d) : n ≤ p*p - p := by
  obtain ⟨j,hj,r⟩ := hit p d q hp h
  have bound : p*j + p ≤ p*p := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left p (show j+1 ≤ p from hj)
  apply Nat.le_of_not_gt
  intro hn
  apply free (p*j) (by omega)
  rw [Nat.mul_assoc, ← Nat.left_distrib]
  exact Nat.mul_dvd_mul_left p r

-- The quotient sequence cannot use only square residues.
theorem residue_obstruction (p q d n r : Nat) (hp : 0 < p)
    (h : Nat.gcd d p = 1) (hr : r < p)
    (nonsquare : ∀ x : Nat, x*x % p ≠ r)
    (covers : ∀ j, p*j < n → ∃ x : Nat, x*x % p = (q+j*d) % p) :
    n ≤ p*p - p := by
  obtain ⟨j,hj,hdiv⟩ := hit p d (q+(p-r)) hp h
  have bound : p*j + p ≤ p*p := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left p (show j+1 ≤ p from hj)
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨x,hx⟩ := covers j (by omega)
  apply nonsquare x
  rw [hx]
  have e : q+j*d+p = r+(q+(p-r)+j*d) := by omega
  calc
    _ = (q+j*d+p) % p := by simp
    _ = r := by
      rw [e, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hr]

#print axioms length_bound
#print axioms residue_obstruction
end PrimeSignature

