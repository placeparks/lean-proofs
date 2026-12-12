/-
Copyright 2026 Rahil Banthia. Apache License, Version 2.0.
Adapted by Hannan Shoukat with OpenAI Codex assistance from Level/Route/{Lead,
Correction,Carry}.lean in anotb/collatz-density-local at 0f1a66dc3d2ceb5f80d608447a8b6fc637759502.
The 66-step construction uses a direct ternary lifting proof and revised slots.
-/
import Core360

namespace Route360

open Finset
open scoped Pointwise

/-- A full period raises the precision by exactly one ternary place.
The leading coefficient of the increment is always 1 modulo 3. -/
private theorem period_lift (k : ℕ) :
    ∃ a : ℤ, (2 : ℤ) ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * (1 + 3 * a) := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 3^k * (1 + 3*a)^2 + (3^k)^2 * (1 + 3*a)^3, ?_⟩
    rw [pow_succ (3 : ℕ) k, ← mul_assoc, pow_mul, ha,
      pow_succ (3 : ℤ) (k+1), pow_succ (3 : ℤ) k]
    ring

private theorem scale_unit {z : ℤ} (hz : ¬ 3 ∣ z) (e : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ e * z := by
  induction e with
  | zero => simpa using hz
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    omega

private theorem two_unit (e : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ e := by
  simpa using scale_unit (z := 1) (by decide) e

private theorem three_choices (v u : ℤ) (hu : ¬ 3 ∣ u) :
    3 ∣ v ∨ 3 ∣ v - u ∨ 3 ∣ v - 2*u := by
  have huv : u%3 = 1 ∨ u%3 = 2 := by omega
  have hvv : v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 := by omega
  rcases hvv with h | h | h
  · exact Or.inl ⟨v/3, by omega⟩
  · rcases huv with k | k
    · exact Or.inr (Or.inl ⟨v/3-u/3, by omega⟩)
    · exact Or.inr (Or.inr ⟨v/3-2*(u/3)-1, by omega⟩)
  · rcases huv with k | k
    · exact Or.inr (Or.inr ⟨v/3-2*(u/3), by omega⟩)
    · exact Or.inr (Or.inl ⟨v/3-u/3, by omega⟩)

/-- Lift a solution by trying the three translates in the new period. -/
private theorem leading_pow (k B : ℕ) (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ e : ℕ, B < e ∧ e ≤ B + 2 * 3 ^ k ∧ (2 : ℤ) ^ e ≡ x [ZMOD (3 : ℤ) ^ (k + 1)] := by
  induction k with
  | zero =>
    have h := two_unit (B+1)
    have e := (three_choices x _ h).resolve_left hx
    rcases e with e | e
    · exact ⟨B+1, by omega, by omega, Int.modEq_iff_dvd.mpr e⟩
    · refine ⟨B+2, by omega, by omega, Int.modEq_iff_dvd.mpr ?_⟩
      rw [pow_succ (2 : ℤ) (B+1), mul_comm]
      exact e
  | succ k ih =>
    obtain ⟨e, he, he', heq⟩ := ih
    obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp heq
    obtain ⟨a,ha⟩ := period_lift k
    have ht := two_unit e
    have hv' := three_choices v _ ht
    rw [pow_succ (3 : ℕ) k, ← mul_assoc, pow_succ (3 : ℤ) (k+1)]
    rcases hv' with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
    · refine ⟨e, he, by omega, Int.modEq_iff_add_fac.mpr ⟨w, ?_⟩⟩
      rw [hv, hw]
      ring
    · refine ⟨e + 2*3^k, by omega, by omega,
        Int.modEq_iff_add_fac.mpr ⟨w - (2:ℤ)^e * a, ?_⟩⟩
      have h : v = (2:ℤ)^e + 3*w := by omega
      rw [hv, h, pow_add (2:ℤ) e, ha]
      ring
    · refine ⟨e + 2*3^k + 2*3^k, by omega, by omega,
        Int.modEq_iff_add_fac.mpr ⟨w - (2:ℤ)^e * (2*a + 3^k * (1+3*a)^2), ?_⟩⟩
      have h : v = 2 * (2:ℤ)^e + 3*w := by omega
      rw [hv, h, pow_add (2:ℤ) (e+2*3^k), pow_add (2:ℤ) e, ha,
        pow_succ (3 : ℤ) k]
      ring

/-- Any full period strictly after `B` contains an exponent giving the requested unit. -/
theorem leading (B : ℕ) (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q] :=
  leading_pow 66 B x hx

/-- Fill the leading position without altering the prescribed tail. -/
theorem lead_word {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) (b : ℕ → ℕ)
    (B : ℕ) (hb : b 1 ≤ B) (hp : 0 < b 64)
    (hm : ∀ j : ℕ, 1 ≤ j → j < 64 → b (j+1) < b j) (hB : B + period < 4*n) :
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
      base n z y - (2^e + tail b) = Q*v ∧ (v : ZMod (P n)) ∈ shifts n z y := by
  have ht : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum ?_) (dvd_pow_self _ (by decide))
    intro j _
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _
  have hx : ¬ (3 : ℤ) ∣ base n z y - tail b := by
    rw [dvd_sub_left ht, base, dvd_sub_left (dvd_mul_of_dvd_left
      (dvd_pow_self (3 : ℤ) (show 66 ≠ 0 by decide)) y)]
    exact scale_unit hz _
  obtain ⟨e, he, he', hmod⟩ := leading B _ hx
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hmod
  have heq : base n z y - (2^e + tail b) = Q*v := by
    rw [← hv]
    omega
  let c : ℕ → ℕ
    | 0 => e
    | j + 1 => b (j + 1)
  have hc : Valid n c := by
    refine ⟨he'.trans_lt hB, hp, ?_⟩
    intro j hj
    cases j with
    | zero => exact hb.trans_lt he
    | succ j => exact hm (j + 1) (Nat.succ_pos j) hj
  exact ⟨e, he, he', v, heq, mem_shifts.mpr ⟨c, v, hc, heq, rfl⟩⟩

/-- The exponents in positions 1 through 62 are shared by both words. -/
private def correctionSlots (t e u v j : ℕ) : ℕ :=
  if j = 0 then e else if j ≤ 62 then t + 70 - j else if j = 63 then t + u else t + v

private theorem correctionValid {n t e u v : ℕ}
    (he : t + 70 < e) (hn : e < 4 * n) (hu : u ≤ 7) (hv : 0 < v) (hvu : v < u) :
    Valid n (correctionSlots t e u v) := by
  refine ⟨hn, ?_, ?_⟩
  · change 0 < t + v
    omega
  · intro j hj
    by_cases hz : j = 0
    · subst j
      change t + 70 - 1 < e
      omega
    by_cases hl : j < 62
    · have h₁ : j + 1 ≤ 62 := hl
      have h₂ : j ≤ 62 := hl.le
      simp only [correctionSlots, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hz,
        ite_eq_left h₁, ite_eq_left h₂]
      omega
    have hlast : j = 62 ∨ j = 63 := by omega
    rcases hlast with rfl | rfl
    · change t + u < t + 70 - 62
      omega
    · change t + v < t + u
      omega

private def correctionPrefix (t : ℕ) : ℤ :=
  ∑ j ∈ range 62, (3 : ℤ) ^ (j+1) * 2 ^ (t + 70 - (j+1))

private theorem correctionTail (t e u v : ℕ) :
    tail (correctionSlots t e u v) =
      correctionPrefix t + 3 ^ 63 * 2 ^ (t+u) + 3 ^ 64 * 2 ^ (t+v) + 3 ^ 65 := by
  have h : (∑ j ∈ range 62, (3 : ℤ) ^ (j+1) * 2 ^ correctionSlots t e u v (j+1)) =
      correctionPrefix t := by
    unfold correctionPrefix
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ 62 := mem_range.mp hj
    simp only [correctionSlots, Nat.succ_ne_zero, ite_false, hj', ite_true]
  unfold tail
  rw [sum_range_succ, sum_range_succ, h]
  rfl

private theorem correctionUnit {n : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z)
    (y : ℤ) (b : ℕ → ℕ) : ¬ (3 : ℤ) ∣ base n z y - tail b := by
  have hd : (3 : ℤ) ∣ tail b := by
    unfold tail
    refine dvd_add (dvd_sum fun j _ => ?_) (dvd_pow_self 3 (by decide))
    exact (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero j)).mul_right _
  have hy : (3 : ℤ) ∣ 3 ^ 66 * y := (dvd_pow_self 3 (by decide)).mul_right _
  rw [dvd_sub_left hd, base, dvd_sub_left hy]
  exact scale_unit hz _

/-- Changing only the last two slots gives the desired power of two.
The common leading exponent enforces the prescribed output fiber. -/
theorem correct {n : ℕ} (hs : Size n) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hl : ∀ (B : ℕ) (x : ℤ), ¬ (3 : ℤ) ∣ x →
      ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ (2 : ℤ) ^ e ≡ x [ZMOD Q])
    (t : ℕ) (ht : t ≤ bits n + extra) :
    (2 : ZMod (P n)) ^ (t + 1) ∈ shifts n z y - shifts n z y := by
  obtain ⟨e, he, he', hc⟩ := hl (t + 70) (base n z y - tail (correctionSlots t 0 3 1))
    (correctionUnit hz y _)
  have hn : e < 4 * n := by
    have hr := bits_room hs
    omega
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp hc
  have h₁ : base n z y - H (correctionSlots t e 3 1) = Q * v := by
    rw [← hv, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = _
    ring
  have h₂ : base n z y - H (correctionSlots t e 7 4) = Q * (v - 2 ^ (t+1)) := by
    rw [mul_sub, ← h₁, H, H, correctionTail, correctionTail]
    change base n z y - (2 ^ e + _) = base n z y - (2 ^ e + _) - _
    simp only [Q, pow_add]
    ring
  refine Finset.mem_sub.mpr ⟨(v : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 3 1, v, correctionValid he hn (by decide) (by decide) (by decide),
      h₁, rfl⟩, ((v - 2 ^ (t+1) : ℤ) : ZMod (P n)), mem_shifts.mpr
    ⟨correctionSlots t e 7 4, v - 2 ^ (t+1),
      correctionValid he hn (by decide) (by decide) (by decide), h₂, rfl⟩, ?_⟩
  push_cast
  ring

private theorem add_pairs {G : Type} [AddCommGroup G] [DecidableEq G]
    {S T : Finset G} {x y : G} (hx : x ∈ S - S) (hy : y ∈ T - T) :
    x + y ∈ (S + T) - (S + T) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_sub.mp hy
  rw [sub_add_sub_comm]
  exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)

/-- Sum the positive and negative representatives of each difference separately. -/
theorem sum_pairs {G : Type} [AddCommGroup G] [DecidableEq G] (T : Finset G)
    {k : ℕ} (v : ℕ → G) (h : ∀ i < k, v i ∈ T - T) :
    (∑ i ∈ range k, v i) ∈ k • T - k • T := by
  induction k with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact Finset.mem_sub.mpr ⟨0, zero_mem_zero, 0, zero_mem_zero, sub_zero _⟩
  | succ k ih =>
    rw [sum_range_succ, succ_nsmul]
    exact add_pairs (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

/-- Each high bit uses one difference, including zero bits. -/
private theorem carry_nonneg {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (z : R) (hz : (0 : R) ∈ T - T) {k : ℕ}
    (hp : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T)
    {a : ℤ} (ha : 0 ≤ a) (hlt : a < (2 : ℤ) ^ k) :
    z * (a : R) ∈ k • T - k • T := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hlt
    have hzero : a = 0 := by omega
    rw [hzero, Int.cast_zero, mul_zero, zero_nsmul]
    exact Finset.mem_sub.mpr ⟨0, zero_mem_zero, 0, zero_mem_zero, sub_zero _⟩
  | succ k ih =>
    have prev : ∀ i < k, z * (↑((2 : ℤ) ^ i) : R) ∈ T - T :=
      fun i hi => hp i (Nat.lt_succ_of_lt hi)
    rw [succ_nsmul]
    by_cases h : a < (2 : ℤ) ^ k
    · simpa only [add_zero] using add_pairs (ih prev ha h) hz
    have hlo : 0 ≤ a - (2 : ℤ) ^ k := sub_nonneg.mpr (le_of_not_gt h)
    have hhi : a - (2 : ℤ) ^ k < (2 : ℤ) ^ k := by
      rw [pow_succ] at hlt
      omega
    have hh := add_pairs (ih prev hlo hhi) (hp k (Nat.lt_succ_self k))
    rw [Int.cast_sub, mul_sub, sub_add_cancel] at hh
    exact hh

private theorem carry_bounded {R : Type} [Ring R] [DecidableEq R] {T : Finset R}
    (b k : ℕ) (hp : ∀ t ≤ b + k, (2 : R) ^ (t + 1) ∈ T - T)
    {c : ℤ} (hc : |c| < (2 : ℤ) ^ k) :
    (2 : R) ^ (b + 1) * (c : R) ∈ k • T - k • T := by
  obtain ⟨x, hx, _⟩ := Finset.mem_sub.mp (hp 0 (Nat.zero_le _))
  have hz : (0 : R) ∈ T - T := by
    simpa only [sub_self] using Finset.sub_mem_sub hx hx
  have high : ∀ i < k, (2 : R) ^ (b + 1) * (↑((2 : ℤ) ^ i) : R) ∈ T - T := by
    intro i hi
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_add, add_right_comm b 1 i]
    exact hp (b + i) (Nat.add_le_add_left hi.le _)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  by_cases h : 0 ≤ c
  · exact carry_nonneg _ hz high h hhi
  have hneg := neg_lt_neg hlo
  rw [neg_neg] at hneg
  have hm := carry_nonneg _ hz high (neg_nonneg.mpr (le_of_not_ge h)) hneg
  rw [Int.cast_neg, mul_neg] at hm
  obtain ⟨a, ha, d, hd, hab⟩ := Finset.mem_sub.mp hm
  refine Finset.mem_sub.mpr ⟨d, hd, a, ha, ?_⟩
  rw [← neg_sub, hab, neg_neg]

/-- A variable number of high bits absorbs a signed carry below the corresponding power. -/
theorem carry_mod {n : ℕ} {T : Finset (ZMod (P n))} (k : ℕ)
    (hp : ∀ t ≤ bits n + k, (2 : ZMod (P n)) ^ (t + 1) ∈ T - T)
    {c : ℤ} (hc : |c| < (2 : ℤ) ^ k) :
    (2 : ZMod (P n)) ^ (bits n + 1) * (c : ZMod (P n)) ∈ k • T - k • T :=
  carry_bounded (R := ZMod (P n)) (T := T) (bits n) k hp hc

#print axioms lead_word
#print axioms correct
#print axioms carry_mod
end Route360
