/- Adapted from Block, Step and Finish by Rahil Banthia (2026, Apache-2.0).
   Changed block length, route depth, height bounds and seed parameters.
   The path lemmas use Axiom Math's accelerated map directly. -/
import Core360
import Level.FormA.Path

open Finset
open CollatzPosDens.Level.DesignP

namespace Route360

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

/-- After removing the first inverse letter, all later terms have a factor of three. -/
private def blockOffset (s : ℕ) (u : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range s, (3 : ℤ) ^ j * 2 ^ u (j + 1)

private theorem blockOffset_step (s : ℕ) (u : ℕ → ℕ) :
    blockOffset (s + 1) u =
      2 ^ u 1 + 3 * blockOffset s (fun j => u (j + 1)) := by
  unfold blockOffset
  rw [sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ', mul_assoc]

/-- The consecutive differences of the remaining lengths are the exact valuations. -/
private theorem blockAux (s : ℕ) (u : ℕ → ℕ) {a : ℕ} {v : ℤ}
    (ha : Odd a) (hend : u s = 0) (hdec : ∀ j < s, u (j + 1) < u j)
    (he : (2 : ℤ) ^ u 0 * a - blockOffset s u = 3 ^ s * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[s] t = a ∧
      2 ^ u 0 * a ≤ 4 ^ s * t ∧ t ≤ 2 ^ u 0 * a := by
  induction s generalizing u a with
  | zero =>
      refine ⟨a, ?_, ha, rfl, ?_, ?_⟩
      · simpa [blockOffset, hend] using he
      · simp [hend]
      · simp [hend]
  | succ s ih =>
      let d := u 0 - u 1
      have hlt : u 1 < u 0 := hdec 0 (Nat.succ_pos _)
      have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
      have hsum : u 1 + d = u 0 := Nat.add_sub_cancel' hlt.le
      have hf : (2 : ℤ) ^ u 1 * (2 ^ d * a - 1) =
          3 * (3 ^ s * v + blockOffset s (fun j => u (j + 1))) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, hsum]
        rw [blockOffset_step, pow_succ' (3 : ℤ) s] at he
        linear_combination he
      have h3 : (3 : ℤ) ∣ 2 ^ d * a - 1 := by
        have hprod : (3 : ℤ) ∣ 2 ^ u 1 * (2 ^ d * a - 1) := ⟨_, hf⟩
        exact (Int.prime_three.dvd_or_dvd hprod).resolve_left (three_not_dvd_two_pow _)
      obtain ⟨y, hy, hyo⟩ := pred_of_dvd hd ha h3
      have hz : (2 : ℤ) ^ d * a - 1 = 3 * y := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hy
        push_cast at h
        linarith only [h]
      rw [hz, mul_left_comm] at hf
      have hrec : (2 : ℤ) ^ u 1 * y - blockOffset s (fun j => u (j + 1)) =
          3 ^ s * v :=
        sub_eq_of_eq_add (mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hf)
      obtain ⟨t, ht, hto, hit, hlo, hhi⟩ :=
        ih (fun j => u (j + 1)) hyo hend (fun j hj => hdec (j + 1) (Nat.succ_lt_succ hj)) hrec
      have heq : 2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := by
        rw [hy, ← mul_assoc, ← pow_add, hsum]
      refine ⟨t, ht, hto, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hit]
        exact collatzAccel_of_eq ha hy
      · have hypos := hyo.pos
        calc
          2 ^ u 0 * a = 2 ^ u 1 * (3 * y + 1) := heq
          _ ≤ 2 ^ u 1 * (4 * y) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (2 ^ u 1 * y) := by ring
          _ ≤ 4 * (4 ^ s * t) := Nat.mul_le_mul_left 4 hlo
          _ = 4 ^ (s + 1) * t := by rw [pow_succ', mul_assoc]
      · rw [heq]
        exact hhi.trans (Nat.mul_le_mul_left (2 ^ u 1) (by omega : y ≤ 3 * y + 1))

/-- A valid block with integral quotient gives a positive odd source at depth 66. -/
theorem block {n a : ℕ} (ha : Odd a) {b : ℕ → ℕ} (hb : Valid n b) {v : ℤ}
    (he : (2 : ℤ) ^ (4 * n) * a - H b = 3 ^ 66 * v) :
    ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[66] t = a ∧
      2^(4*n)*a ≤ 4^66*t ∧ t ≤ 2^(4*n)*a := by
  let u : ℕ → ℕ
    | 0 => 4 * n
    | j + 1 => if j < 65 then b j else 0
  have hmid (j : ℕ) (hj : j < 65) : u (j + 1) = b j := by simp [u, hj]
  have hend : u 66 = 0 := by simp [u]
  have hdec : ∀ j < 66, u (j + 1) < u j := by
    rintro (_ | j) hj
    · rw [hmid 0 (by decide)]
      exact hb.1
    · rw [hmid j (by omega)]
      by_cases h : j < 64
      · rw [hmid (j + 1) (by omega)]
        exact hb.2.2 j h
      · have : j = 64 := by omega
        subst j
        rw [hend]
        exact hb.2.1
  have hoff : blockOffset 66 u = H b := by
    have hterms : (∑ j ∈ range 65, (3 : ℤ) ^ j * 2 ^ u (j + 1)) =
        ∑ j ∈ range 65, (3 : ℤ) ^ j * 2 ^ b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmid j (mem_range.mp hj)]
    calc
      blockOffset 66 u = (∑ j ∈ range (64+1), (3 : ℤ) ^ j * 2 ^ b j) + 3^65 := by
        unfold blockOffset
        rw [sum_range_succ _ 65, hterms, hend, pow_zero, mul_one]
      _ = H b := by
        rw [sum_range_succ']
        simp only [H, tail, pow_zero, one_mul]
        rw [add_comm _ ((2 : ℤ) ^ b 0), add_assoc]
  apply blockAux 66 u ha hend hdec
  rw [hoff]
  exact he


private theorem lift_block {n : ℕ} (hn : 1 ≤ n) {z y : ℤ} {u : ℕ}
    (x t : ZMod (P n)) (ht : t ∈ shifts n z y)
    (hu : (u : ℤ) ≡ z + Q * (x.val : ℤ) [ZMOD (3 : ℤ) ^ (n + 66)]) :
    ∃ (b : ℕ → ℕ) (v' : ℤ), Valid n b ∧
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 66 * v' ∧
      v' ≡ y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * x + t).val : ℤ) [ZMOD (3 : ℤ) ^ n] := by
  obtain ⟨b, v, hb, he, hv⟩ := mem_shifts.mp ht
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hu.symm
  let r := ((2 : ZMod (P n)) ^ (4 * n) * x + t).val
  have hr : ((r : ℤ) : ZMod (P n)) =
      (((2 : ℤ) ^ (4 * n) * x.val + v : ℤ) : ZMod (P n)) := by
    unfold r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val, hv]
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (P n)).mp hr
  have hsum : (2 : ℤ) ^ (4 * n) * x.val + v = r + (P n : ℤ) * d := by
    rw [← hd]
    ring
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let k := d + (2 : ℤ) ^ (4 * n) * c
  refine ⟨b, y + 3 * (r : ℤ) + 3 ^ n * k, hb, ?_, ?_⟩
  · calc
      (2 : ℤ) ^ (4 * n) * u - H b =
          base n z y - H b + 3 ^ 66 * (y + 3 * (2 ^ (4 * n) * (x.val : ℤ) + v)
          + 3 ^ n * (2 ^ (4 * n) * c)) - Q * v := by
            rw [hc, pow_add (3 : ℤ) n 66]
            unfold base Q
            ring
      _ = _ := by
        rw [he, hsum, hp]
        unfold k
        ring
  · exact (Int.modEq_iff_add_fac.mpr ⟨k, rfl⟩).symm

private theorem block_growth {n u t : ℕ} (hn : 132 + 100000 ≤ 4 * n)
    (h : 2 ^ (4 * n) * u ≤ 4 ^ 66 * t) : 2 ^ 100000 * u ≤ t := by
  have h' : 2 ^ (132 + 100000) * u ≤ 4 ^ 66 * t :=
    (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hn)).trans h
  rw [pow_add, mul_assoc, show (2 : ℕ) ^ 132 = 4 ^ 66 by norm_num] at h'
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

theorem route_step {q i : ℕ} (hq : 2 ^ 121 ≤ q) (a : ℤ)
    (hblock : ∀ {n u : ℕ}, Odd u → ∀ {b : ℕ → ℕ}, Valid n b → ∀ {v : ℤ},
      (2 : ℤ) ^ (4 * n) * u - H b = 3 ^ 66 * v →
      ∃ t : ℕ, (t : ℤ) = v ∧ Odd t ∧ collatzAccel^[66] t = u ∧
        2 ^ (4 * n) * u ≤ 4 ^ 66 * t ∧ t ≤ 2 ^ (4 * n) * u) :
    Link (q + 66 * i) (Routes q a i) (Routes q a (i + 1)) := by
  intro z y _ _ x s hs prev u ho hu
  let n := q + 66 * i
  have hn : 2 ^ 121 ≤ n := hq.trans (Nat.le_add_right _ _)
  have hstep : q + 66 * (i + 1) = n + 66 := by unfold n; omega
  rw [hstep] at hu
  obtain ⟨b, v, hb, he, hv⟩ := lift_block (n := n) (by omega) x s hs hu
  obtain ⟨t, ht, hodd, hT, hlo, hhi⟩ := hblock ho hb he
  rw [← ht] at hv
  obtain ⟨w, hw, hW, hres, hlow, hhigh⟩ := prev t hodd hv
  change collatzAccel^[66 * i] w = t at hW
  refine ⟨w, hw, ?_, hres, ?_, ?_⟩
  · change collatzAccel^[66 * (i+1)] w = u
    rw [show 66 * (i + 1) = 66 + 66 * i by omega, Function.iterate_add_apply, hW, hT]
  · have htg : 2 ^ 100000 * u ≤ t := block_growth (n := n) (by omega) hlo
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ htg).trans hlow
  · calc
      w ≤ 2 ^ (4 * i * n) * t := hhigh
      _ ≤ 2 ^ (4 * i * n) * (2 ^ (4 * n) * u) := Nat.mul_le_mul_left _ hhi
      _ = 2 ^ (4 * (i + 1) * n) * u := by
        rw [← mul_assoc, ← pow_add, show 4 * i * n + 4 * n = 4 * (i + 1) * n by ring]
      _ ≤ 2 ^ (4 * (i + 1) * (q + 66 * (i + 1))) * u := by
        rw [hstep]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))


/-- An odd representative of the desired class gives a unit precursor
at one extra digit.  Lift the congruence and divide the numerator by three. -/
private theorem last_letter {q i : ℕ} (h : AllRoutes (q + 1) i)
    (y : ZMod (3 ^ q)) :
    ∃ t M : ℕ, Odd M ∧ 3 * M + 1 = 2 * t ∧
      2 ^ (100000 * i) ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 1 + 66 * i)) ∧
      collatzAccel^[66 * i + 1] M = 1 ∧ (M : ZMod (3 ^ q)) = y := by
  obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ q) := Odd.pow (by decide)
  let b : ℤ := y.val + ((y.val : ℤ) + 1) * k
  have hb : 2 * b + 1 = (y.val : ℤ) + 3 ^ q * ((y.val : ℤ) + 1) := by
    rw [hk]
    unfold b
    ring
  let a : ℤ := 3 * b + 2
  have ha : ¬ (3 : ℤ) ∣ a := by unfold a; omega
  obtain ⟨t, ht, hr, hm, hl, hu⟩ := h a ha 1 (by decide) (by simp)
  change collatzAccel^[66 * i] t = 1 at hr
  rw [mul_one] at hl hu
  rw [Int.modEq_iff_dvd, pow_succ] at hm
  obtain ⟨c, hc⟩ := hm
  let z : ℤ := (y.val : ℤ) + 1 - 2 * c
  have he : 2 * (t : ℤ) - 1 = 3 * ((y.val : ℤ) + 3 ^ q * z) := by
    unfold a at hc
    unfold z
    linear_combination -2 * hc + 3 * hb
  obtain ⟨M, hM, ho⟩ := CollatzPosDens.Level.DesignP.pred_of_dvd (d := 1)
    (by decide) ht ⟨(y.val : ℤ) + 3 ^ q * z, by simpa only [pow_one] using he⟩
  refine ⟨t, M, ho, by simpa only [pow_one] using hM, hl, hu, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, CollatzPosDens.Level.DesignP.collatzAccel_of_eq ht hM, hr]
  · have hM' : 3 * (M : ℤ) + 1 = 2 * t := by exact_mod_cast (by simpa using hM :
        3 * M + 1 = 2 * t)
    have hval : (M : ℤ) = (y.val : ℤ) + 3 ^ q * z := by omega
    have hcast : ((M : ℤ) : ZMod (3 ^ q)) = ((y.val : ℤ) : ZMod (3 ^ q)) := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      push_cast
      rw [Int.modEq_iff_dvd]
      exact ⟨-z, by rw [hval]; ring⟩
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    exact hcast


-- The seed interface is definitionally the upstream FormAq, with ZMod exposed.
def Seed (q H R : ℕ) : Prop :=
  ∀ y : ZMod (3 ^ q), ∃ M r : ℕ, Odd M ∧ 2 ^ 66176 < M ∧ M < 2 ^ H ∧ r ≤ R ∧
    collatzAccel^[r] M = 1 ∧ (M : ZMod (3 ^ q)) = y

private theorem last_lower {M t i a : ℕ} (hi : 1 ≤ i) (ha : a < 100000)
    (hp : 2 ≤ 2 ^ a) (hM : 3 * M + 1 = 2 * t) (hl : 2 ^ (100000 * i) ≤ t) :
    2 ^ a < M := by
  have ht : 2 ^ a * 2 ≤ t := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl
  generalize (2 : ℕ) ^ a = X at ht hp ⊢
  omega

/-- Keep the outer height power symbolic throughout the conversion to a seed. -/
private theorem route_seed_aux {q i H R : ℕ} (hi : 1 ≤ i) (h : AllRoutes (q + 1) i)
    (hs : 66 * i + 1 ≤ R ∧ 4 * i * (q + 1 + 66 * i) ≤ H) :
    Seed q H R := by
  intro y
  obtain ⟨t, M, ho, hM, hl, hu, hr, hres⟩ := last_letter h y
  refine ⟨M, 66 * i + 1, ho, ?_, ?_, hs.1, hr, hres⟩
  · exact last_lower (a := 66176) hi (by decide) (Nat.le_self_pow (by decide) 2) hM hl
  · exact lt_of_lt_of_le (show M < t by omega)
      (hu.trans (Nat.pow_le_pow_right (by decide) hs.2))


def conductor : ℕ := 3984360917365285336676777750216164893

theorem seed_of_all (h : AllRoutes (conductor + 1) (2^175)) :
    Seed conductor (268*2^350) (2^182) :=
  route_seed_aux (by decide) h (by decide)

#print axioms block
#print axioms route_step
#print axioms seed_of_all
end Route360
