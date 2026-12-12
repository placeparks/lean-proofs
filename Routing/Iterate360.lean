/- Copyright 2026 Rahil Banthia. Apache-2.0.
   Adapted from Level/Route/{Fiber,Slices,MaxFiber,Transfer,Threshold,Iteration}.
   Modifications by Hannan Shoukat with OpenAI Codex assistance for the 66-step
   clipped-deficit argument and the new precision thresholds. -/
import Core360
import Growth

namespace Route360

open Finset
open scoped Pointwise

set_option maxHeartbeats 1500000

/-! ## Ternary fibers and slices at distance 66 -/

noncomputable def fiber (n : ℕ) (p : ℤ → Prop) (y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (y + 3 * (u.val : ℤ))

noncomputable def slice (n : ℕ) (p : ℤ → Prop) (z : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun u => p (z + Q * (u.val : ℤ))

lemma P_next {n : ℕ} (hn : 1 ≤ n) : P (n + 66) = 3 ^ 66 * P n := by
  unfold P
  rw [show n + 66 - 1 = 66 + (n - 1) by omega, pow_add]

open Classical in
private theorem count_representatives (m : ℕ) [NeZero m] (p : ℤ → Prop) (y d : ℤ) :
    (univ.filter fun u : ZMod m => p (y + d * (u.val : ℤ))).card =
      ∑ i ∈ range m, if p (y + d * (i : ℤ)) then 1 else 0 := by
  rw [card_filter]
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr u.val_lt) ?_ ?_ ?_
  · exact fun _ _ _ _ h => ZMod.val_injective m h
  · intro i hi
    exact ⟨(i : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · exact fun _ _ => rfl

private theorem sum_digit_blocks (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a * b), f i = ∑ r ∈ range a, ∑ k ∈ range b, f (a * k + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

theorem fiber_count {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) (y : ℤ) :
    (fiber (n + 66) p y).card =
      ∑ r ∈ range (3 ^ 66), (slice n p (y + 3 * (r : ℤ))).card := by
  classical
  unfold fiber slice
  rw [count_representatives, P_next hn, sum_digit_blocks]
  refine sum_congr rfl fun r _ => ?_
  rw [count_representatives]
  refine sum_congr rfl fun k _ => ?_
  have h : y + 3 * ((↑(3 ^ 66 * k + r : ℕ)) : ℤ) =
      y + 3 * (r : ℤ) + Q * (k : ℤ) := by
    unfold Q
    push_cast
    ring
  rw [h]

private lemma scale_bijective (n : ℕ) :
    Function.Bijective ((2 : ZMod (P n)) ^ (4 * n) * ·) := by
  have h : IsUnit (2 : ZMod (P n)) := by
    have hc : Nat.Coprime 2 (P n) := by
      unfold P
      exact Nat.Coprime.pow_right _ (show Nat.Coprime 2 3 by decide)
    simpa using (ZMod.isUnit_iff_coprime 2 (P n)).2 hc
  exact IsUnit.isUnit_iff_mulLeft_bijective.mp (h.pow _)

private lemma fiber_at {n : ℕ} {p : ℤ → Prop} {y : ℤ} {u : ZMod (P n)} :
    u ∈ fiber n p y ↔ p (y + 3 * (u.val : ℤ)) := by
  classical
  simp [fiber]

private lemma slice_at {n : ℕ} {r : ℤ → Prop} {z : ℤ} {u : ZMod (P n)} :
    u ∈ slice n r z ↔ r (z + Q * (u.val : ℤ)) := by
  classical
  simp [slice]

/-- Every difference of a source fiber element and an allowed shift is
the rescaled coordinate of a reachable slice element. -/
lemma forward_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    (fiber n p y + (-shifts n z y)).card ≤ (slice n r z).card := by
  classical
  rw [← card_image_of_injective (slice n r z) (scale_bijective n).1]
  apply card_le_card
  intro v hv
  obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_neg.mp hs
  obtain ⟨u, hu⟩ := (scale_bijective n).2 (x + -t)
  change (2 : ZMod (P n)) ^ (4 * n) * u = x + -t at hu
  refine mem_image.mpr ⟨u, ?_, hu⟩
  refine slice_at.mpr (h z y hz hy u t ht ?_)
  rw [hu, add_assoc, neg_add_cancel, add_zero]
  exact fiber_at.mp hx

/-- The same rescaling sends a missed slice into the complement of the
source fiber for every allowed shift. -/
lemma back_sum {n : ℕ} {p r : ℤ → Prop} {z y : ℤ} (h : Link n p r)
    (hz : ¬ (3 : ℤ) ∣ z) (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ A : Finset (ZMod (P n)), A.card = (slice n (fun x => ¬ r x) z).card ∧
      (A + shifts n z y).card ≤ (fiber n (fun x => ¬ p x) y).card := by
  classical
  refine ⟨(slice n (fun x => ¬ r x) z).image ((2 : ZMod (P n)) ^ (4 * n) * ·),
    card_image_of_injective _ (scale_bijective n).1, card_le_card ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
  refine fiber_at.mpr (fun hp => ?_)
  exact (slice_at.mp hu) (h z y hz hy u t ht hp)

private lemma unit_shift {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (r : ℕ) :
    ¬ (3 : ℤ) ∣ y + 3 * (r : ℤ) :=
  fun h => hy ((dvd_add_left (dvd_mul_right (3 : ℤ) (r : ℤ))).mp h)

theorem small_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 66 ≤ (fiber (n + 66) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_min_image (range (3 ^ 66)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using card_nsmul_le_sum _ f (f r) hr

theorem large_slice {n : ℕ} (hn : 1 ≤ n) (p : ℤ → Prop) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    ∃ z : ℤ, ¬ (3 : ℤ) ∣ z ∧ (slice n p z).card * 3 ^ 66 ≥ (fiber (n + 66) p y).card := by
  let f (r : ℕ) := (slice n p (y + 3 * (r : ℤ))).card
  obtain ⟨r, _, hr⟩ := exists_max_image (range (3 ^ 66)) f ⟨0, mem_range.mpr (by positivity)⟩
  refine ⟨y + 3 * (r : ℤ), unit_shift hy r, ?_⟩
  rw [fiber_count hn, Nat.mul_comm]
  simpa only [card_range, smul_eq_mul] using sum_le_card_nsmul _ f (f r) hr

theorem fiber_compl (n : ℕ) (p : ℤ → Prop) (y : ℤ) :
    (fiber n p y).card + (fiber n (fun x => ¬ p x) y).card = P n := by
  classical
  unfold fiber
  rw [card_filter_add_card_filter_not, card_univ, ZMod.card]

/-! ## One link with the shifted and clipped logarithmic deficit -/

noncomputable def loss (n k : ℕ) : ℝ := DiagonalGrowth.deficit (P n) k
noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (16 / 3 : ℝ)

private lemma scale_nonnegative (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma loss_anti (n : ℕ) {k l : ℕ} (hk : 0 < k) (h : k ≤ l) :
    loss n l ≤ loss n k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : (k : ℝ) ≤ l := by exact_mod_cast h
  apply max_le_max le_rfl
  refine sub_le_sub ?_ le_rfl
  exact Real.log_le_log (div_pos hp (hk'.trans_le h'))
    (div_le_div_of_nonneg_left hp.le hk' h')

private lemma loss_next {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    loss (n + 66) (k * 3 ^ 66) = loss n k := by
  unfold loss DiagonalGrowth.deficit
  rw [P_next hn, Nat.mul_comm k, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

private lemma grow_sum {n : ℕ} (hs : Size n) {A T : Finset (ZMod (P n))}
    (ha : A.Nonempty) (ht : (2^53-1)*P n ≤ 2^53 * (cost n • T - cost n • T).card)
    (U : Finset (ZMod (P n))) (hU : U ∈ ({T,-T} : Finset (Finset (ZMod (P n))))) :
    (A + U).Nonempty ∧ loss n (A + U).card * scale (n + 66) ≤ loss n A.card * scale n := by
  unfold loss scale
  rw [Nat.cast_add, Nat.cast_ofNat]
  exact DiagonalGrowth.both (cost_pos n) (by unfold P; positivity) (cost_le hs) ha ht U hU

/-- A nonempty source fiber propagates to every unit target with controlled loss. -/
theorem fwd {n : ℕ} {p r : ℤ → Prop} (hs : Size n) (hc : Covers n) (hl : Link n p r)
    {y z : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (h : (fiber n p y).Nonempty) :
    (fiber (n + 66) r z).Nonempty ∧
    loss (n + 66) (fiber (n + 66) r z).card * scale (n + 66) ≤
      loss n (fiber n p y).card * scale n := by
  have hn : 1 ≤ n := le_trans (by norm_num) hs.1
  obtain ⟨t, ht, hsmall⟩ := small_slice hn r hz
  obtain ⟨hne, hg⟩ := grow_sum hs h (hc t y ht) (-shifts n t y) (by simp)
  have hcard := (Nat.mul_le_mul_right (3 ^ 66) (forward_sum hl ht hy)).trans hsmall
  have hpos := Nat.mul_pos hne.card_pos (show 0 < 3 ^ 66 by positivity)
  refine ⟨card_pos.mp (hpos.trans_le hcard), ?_⟩
  have hdrop := loss_anti (n + 66) hpos hcard
  rw [loss_next hn] at hdrop
  exact (mul_le_mul_of_nonneg_right hdrop (scale_nonnegative _)).trans hg

/-- A missing target forces a missing source in every unit fiber. -/
theorem bwd {n : ℕ} {p r : ℤ → Prop} (hs : Size n) (hc : Covers n) (hl : Link n p r)
    {y z : ℤ} (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (h : (fiber (n + 66) (fun x => ¬ r x) z).Nonempty) :
    (fiber n (fun x => ¬ p x) y).Nonempty ∧
    loss n (fiber n (fun x => ¬ p x) y).card * scale (n + 66) ≤
      loss (n + 66) (fiber (n + 66) (fun x => ¬ r x) z).card * scale n := by
  have hn : 1 ≤ n := le_trans (by norm_num) hs.1
  obtain ⟨t, ht, hlarge⟩ := large_slice hn (fun x => ¬ r x) hz
  obtain ⟨A, hcard, hback⟩ := back_sum hl ht hy
  rw [← hcard] at hlarge
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hpos := h.card_pos.trans_le hlarge
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  obtain ⟨hne, hg⟩ := grow_sum hs ha (hc t y ht) (shifts n t y) (by simp)
  refine ⟨card_pos.mp (hne.card_pos.trans_le hback), ?_⟩
  have hdrop := loss_anti n hne.card_pos hback
  have hstart := loss_anti (n + 66) h.card_pos hlarge
  rw [loss_next hn] at hstart
  exact (mul_le_mul_of_nonneg_right hdrop (scale_nonnegative _)).trans
    (hg.trans (mul_le_mul_of_nonneg_right hstart (scale_nonnegative _)))

/-! ## Precision bounds in both directions -/

set_option exponentiation.threshold 1024

private theorem log_period_le (n : ℕ) : Real.log (P n : ℝ) ≤ 2 * (n : ℝ) := by
  unfold P
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h3 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ (((n - 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1))
      (by norm_num)
    _ = _ := mul_comm _ _

private theorem log_two_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

private theorem cast_pow_lower {n a : ℕ} (h : 2 ^ a ≤ n) :
    (2 : ℝ) ^ a ≤ (n : ℝ) := by
  exact_mod_cast h

private theorem rpow_upper {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (h : x ≤ 2 ^ a)
    (hy : 0 ≤ y) (hab : (a : ℝ) * y ≤ (b : ℝ)) :
    x ^ y ≤ (2 : ℝ) ^ b := by
  calc
    _ ≤ ((2 : ℝ) ^ a) ^ y := Real.rpow_le_rpow hx h hy
    _ = (2 : ℝ) ^ ((a : ℝ) * y) := (Real.rpow_natCast_mul (by norm_num) a y).symm
    _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
    _ = _ := Real.rpow_natCast _ _

private theorem rpow_lower {x y : ℝ} {a b : ℕ} (h : (2 : ℝ) ^ a ≤ x)
    (hy : 0 ≤ y) (hab : (b : ℝ) ≤ (a : ℝ) * y) :
    (2 : ℝ) ^ b ≤ x ^ y := by
  calc
    _ = (2 : ℝ) ^ (b : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((a : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
    _ = ((2 : ℝ) ^ a) ^ y := Real.rpow_natCast_mul (by norm_num) a y
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h hy

/-- A power of 3 in the intermediate precision supplies the needed margin. -/
theorem good_threshold {q r : ℕ} (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hr : 3 * 2 ^ 144 ≤ r) :
    Real.log (P q : ℝ) * ((q : ℝ) ^ (16 / 3 : ℝ)) <
      2 / 5 * ((r : ℝ) ^ (16 / 3 : ℝ)) := by
  have hq₀ : 0 ≤ (q : ℝ) := le_trans (by positivity) (cast_pow_lower hq)
  have hq₁ : (q : ℝ) ≤ 2 ^ 122 := by exact_mod_cast hq'
  have hq₂ : (q : ℝ) ^ (16 / 3 : ℝ) ≤ 2 ^ 651 :=
    rpow_upper hq₀ hq₁ (by norm_num) (by norm_num)
  have hr₀ : (3 : ℝ) * 2 ^ 144 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₁ : (3 : ℝ) ^ 5 * 2 ^ 768 ≤ (r : ℝ) ^ (16 / 3 : ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hr₀ (by norm_num))
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h3 : (3 : ℝ) ^ 5 ≤ (3 : ℝ) ^ (16 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 5]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ 768 ≤ ((2 : ℝ) ^ 144) ^ (16 / 3 : ℝ) :=
      rpow_lower (a := 144) le_rfl (by norm_num) (by norm_num)
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  calc
    _ ≤ (2 * 2 ^ 122 : ℝ) * 2 ^ 651 :=
      mul_le_mul ((log_period_le q).trans (mul_le_mul_of_nonneg_left hq₁ (by norm_num)))
        hq₂ (Real.rpow_nonneg hq₀ _) (by positivity)
    _ < (2 / 5 : ℝ) * (3 ^ 5 * 2 ^ 768) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hr₁ (by norm_num)

/-- Weight at the final precision dominates the maximum log loss of a singleton. -/
theorem bad_threshold {r n : ℕ} (hr' : r ≤ 2 ^ 146) (hn : 2 ^ 181 ≤ n) :
    Real.log (P n : ℝ) * ((r : ℝ) ^ (16 / 3 : ℝ)) <
      2 / 5 * ((n : ℝ) ^ (16 / 3 : ℝ)) := by
  have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hr₁ : (r : ℝ) ≤ 2 ^ 146 := by exact_mod_cast hr'
  have hr₂ : (r : ℝ) ^ (16 / 3 : ℝ) ≤ 2 ^ 779 :=
    rpow_upper hr₀ hr₁ (by norm_num) (by norm_num)
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) (cast_pow_lower hn)
  have hn₁ : (2 : ℝ) ^ 784 ≤ (n : ℝ) ^ (13 / 3 : ℝ) :=
    rpow_lower (cast_pow_lower hn) (by norm_num) (by norm_num)
  have gap : (2 * 2 ^ 779 : ℝ) < 2 / 5 * 2 ^ 784 := by norm_num
  calc
    _ ≤ 2 * (n : ℝ) * 2 ^ 779 :=
      mul_le_mul (log_period_le n) hr₂ (Real.rpow_nonneg hr₀ _) (by positivity)
    _ = (2 * 2 ^ 779 : ℝ) * n := mul_right_comm _ _ _
    _ < ((2 / 5 : ℝ) * 2 ^ 784) * n := mul_lt_mul_of_pos_right gap hn₀
    _ ≤ (2 / 5 * ((n : ℝ) ^ (13 / 3 : ℝ))) * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₁ (by norm_num)) hn₀.le
    _ = _ := by
      rw [show (16 / 3 : ℝ) = 1 + 13 / 3 by norm_num, Real.rpow_add hn₀,
        Real.rpow_one, mul_right_comm, mul_assoc]

/-! ## Iteration up to the collision of the two majorities -/

private theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

private theorem singleton_loss {n : ℕ} {p : ℤ → Prop} {y : ℤ}
    (h : (fiber n p y).Nonempty) : loss n (fiber n p y).card ≤ Real.log (P n : ℝ) := by
  have hc : (1 : ℝ) ≤ (fiber n p y).card := by
    exact_mod_cast (show 1 ≤ (fiber n p y).card from h.card_pos)
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hP : 1 ≤ (P n : ℝ) := by
    exact_mod_cast (show 1 ≤ P n from (show 0 < P n by unfold P; positivity))
  apply max_le (Real.log_nonneg hP)
  exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/100)).trans
    (Real.log_le_log (by positivity) (div_le_self hp.le hc))

private theorem majority {n k : ℕ} (hk : 0 < k) (h : loss n k < 2/5) : P n < 2 * k := by
  have hp : 0 < (P n : ℝ) := by unfold P; positivity
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log ((P n : ℝ) / k) - 1/100 < 2/5 :=
    lt_of_le_of_lt (le_max_right _ _) h
  have hlt : (P n : ℝ) / k < 2 := by
    by_contra! he
    linarith only [hlog, Real.log_le_log (by norm_num : (0:ℝ) < 2) he, log_two_lb]
  exact_mod_cast (div_lt_iff₀ hkr).mp hlt

private theorem forward {q m : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ m → Size (q + 66 * i))
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ i, Link (q + 66 * i) (Routes q a i) (Routes q a (i + 1))) :
    ∀ i, i ≤ m →
    (fiber (q + 66 * i) (Routes q a i) a).Nonempty ∧
      loss (q + 66 * i) (fiber (q + 66 * i) (Routes q a i) a).card * scale (q + 66 * i) ≤
        Real.log (P q : ℝ) * scale q := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.mul_zero, Nat.add_zero]
    have h : (fiber q (Routes q a 0) a).Nonempty := by
      classical
      refine ⟨0, ?_⟩
      simp only [fiber, mem_filter, mem_univ, ZMod.val_zero, Int.natCast_zero,
        mul_zero, add_zero, true_and]
      intro v ho hv
      refine ⟨v, ho, ?_, ?_, ?_, ?_⟩
      · simp
      · simpa using hv
      · simp
      · simp
    exact ⟨h, mul_le_mul_of_nonneg_right (singleton_loss h) (by unfold scale; positivity)⟩
  | succ i ih =>
    intro hi
    have hsi := hsize i (Nat.le_of_succ_le hi)
    obtain ⟨h0,h1⟩ := ih (Nat.le_of_succ_le hi)
    have f := fwd hsi (hc _ hsi) (hl i) ha ha h0
    rw [show q + 66 * (i + 1) = q + 66 * i + 66 by ring]
    exact ⟨f.1, f.2.trans h1⟩

private theorem back {q m : ℕ} {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (hsize : ∀ i, i ≤ m → Size (q + 66 * i))
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ i, Link (q + 66 * i) (Routes q a i) (Routes q a (i + 1)))
    (j : ℕ) :
    ∀ i, j < i → i ≤ m → ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
    (fiber (q + 66 * i) (fun x => ¬ Routes q a i x) z).Nonempty →
    (fiber (q + 66 * j) (fun x => ¬ Routes q a j x) a).Nonempty ∧
      loss (q + 66 * j) (fiber (q + 66 * j) (fun x => ¬ Routes q a j x) a).card *
        scale (q + 66 * i) ≤
      loss (q + 66 * i) (fiber (q + 66 * i) (fun x => ¬ Routes q a i x) z).card *
        scale (q + 66 * j) := by
  intro i
  induction i with
  | zero => intro hi; exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    intro hji hi z hz h0
    have hsi := hsize i (Nat.le_of_succ_le hi)
    rw [show q + 66 * (i + 1) = q + 66 * i + 66 by ring] at h0 ⊢
    obtain ⟨h1,h2⟩ := bwd hsi (hc _ hsi) (hl i) ha hz h0
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hji) with h | h
    · subst j
      exact ⟨h1,h2⟩
    obtain ⟨h3,h4⟩ := ih h (Nat.le_of_succ_le hi) a ha h1
    refine ⟨h3, ?_⟩
    have hp := scale_pos (lt_of_lt_of_le (by positivity) hsi.1)
    apply le_of_mul_le_mul_right _ hp
    have hu := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ scale (q + 66 * i + 66) by unfold scale; positivity)
    have hv := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ scale (q + 66 * j) by unfold scale; positivity)
    linear_combination hu + hv

private theorem all_at_aux {q i j : ℕ} (hj : j < i)
    (hr : 3 * 2 ^ 144 ≤ q + 66 * j) (hr' : q + 66 * j ≤ 2 ^ 146)
    (hn : 2 ^ 181 ≤ q + 66 * i) (hsize : ∀ k, k ≤ i → Size (q + 66 * k))
    (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 66 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q i := by
  intro a ha
  obtain ⟨hpos,hle⟩ := forward ha hsize hc (hl a) j hj.le
  have hgood := majority hpos.card_pos
    (lt_of_mul_lt_mul_right (hle.trans_lt (good_threshold hq hq' hr))
      (show 0 ≤ scale (q + 66 * j) by unfold scale; positivity))
  by_contra hbad
  have hf : (fiber (q + 66 * i) (fun x => ¬ Routes q a i x) 1).Nonempty := by
    classical
    refine ⟨0, ?_⟩
    simpa [fiber] using hbad
  obtain ⟨hbp,hbl⟩ := back ha hsize hc (hl a) j i hj le_rfl 1 (by norm_num) hf
  have hbound := hbl.trans (mul_le_mul_of_nonneg_right (singleton_loss hf)
    (show 0 ≤ scale (q + 66 * j) by unfold scale; positivity))
  have hbad' := majority hbp.card_pos
    (lt_of_mul_lt_mul_right (hbound.trans_lt (bad_threshold hr' hn))
      (show 0 ≤ scale (q + 66 * i) by unfold scale; positivity))
  have ht := fiber_compl (q + 66 * j) (Routes q a j) a
  omega

theorem all_at {q : ℕ} (hq : 2 ^ 121 ≤ q) (hq' : q ≤ 2 ^ 122)
    (hc : ∀ n, Size n → Covers n)
    (hl : ∀ (a : ℤ) (i : ℕ), Link (q + 66 * i) (Routes q a i) (Routes q a (i + 1))) :
    AllRoutes q (2 ^ 175) := by
  let j : ℕ := 3 * 2 ^ 138
  let i : ℕ := 2 ^ 175
  have hj : j < i := by unfold j i; omega
  have hr : 3 * 2 ^ 144 ≤ q + 66 * j := by unfold j; omega
  have hr' : q + 66 * j ≤ 2 ^ 146 := by unfold j; omega
  have hn : 2 ^ 181 ≤ q + 66 * i := by unfold i; omega
  have hsize : ∀ k, k ≤ i → Size (q + 66 * k) := by
    intro k hk
    unfold Size
    unfold i at hk
    constructor <;> omega
  exact all_at_aux hj hr hr' hn hsize hq hq' hc hl

#print axioms all_at
end Route360
