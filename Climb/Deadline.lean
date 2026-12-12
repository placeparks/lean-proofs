import Std

/-!
Deterministic steps for a finite-time Collatz certificate. The clock counts
ordinary steps, so an odd shortcut costs two steps. All targets are allowed.
No estimate on the frequency of the hypotheses is assumed or proved here.
-/

namespace Climb.Deadline

def step (n : Nat) := if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => step (orbit x i)

def budget (x : Nat) := 8 * (x.log2 + 1)

def g (t x : Nat) : Nat := if ∃ i ≤ budget x, orbit x i = t then 1 else 0

theorem g_eq_one {t x : Nat} :
    g t x = 1 ↔ ∃ i ≤ budget x, orbit x i = t := by
  simp [g]

theorem append (x i j : Nat) :
    orbit x (i + j) = orbit (orbit x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

theorem transfer {x y t i : Nat} (path : orbit x i = y)
    (room : i + budget y ≤ budget x) (cert : g t y = 1) : g t x = 1 := by
  obtain ⟨j, hj, hit⟩ := g_eq_one.mp cert
  exact g_eq_one.mpr ⟨i + j, by omega, by rw [append, path, hit]⟩

-- k odd steps and S halvings. The loss of less than one bit from
-- rounding the required drop down is covered by the slack for k ≥ 100.
theorem deadline_transfer {x y t k S : Nat} (path : orbit x (k + S) = y)
    (drop : y.log2 + 2 * k / 5 ≤ x.log2)
    (large : 100 ≤ k) (central : 100 * S ≤ 201 * k)
    (cert : g t y = 1) : g t x = 1 := by
  exact transfer path (by unfold budget; omega) cert

theorem double_start {x t : Nat} (pos : 0 < x) (cert : g t x = 1) :
    g t (2 * x) = 1 := by
  have h : 2 ^ x.log2 ≤ x := (Nat.le_log2 (by omega : x ≠ 0)).mp (Nat.le_refl _)
  have rise : x.log2 + 1 ≤ (2 * x).log2 := by
    apply (Nat.le_log2 (by omega : 2 * x ≠ 0)).mpr
    rw [Nat.pow_succ]
    omega
  have path : orbit (2 * x) 1 = x := by simp [orbit, step]
  exact transfer path (by unfold budget; omega) cert

theorem dyadic_lift {x t : Nat} (pos : 0 < x) (cert : g t x = 1) (a : Nat) :
    g t (2 ^ a * x) = 1 := by
  induction a with
  | zero => simpa using cert
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    exact double_start (Nat.mul_pos (Nat.pow_pos (by decide)) pos) ih

-- A synchronized meeting makes all later visits identical.
theorem same_tail {x y i : Nat} (meet : orbit x i = orbit y i) {j : Nat}
    (later : i ≤ j) : orbit x j = orbit y j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le later
  rw [append, append, meet]

theorem fusion_hits {x y t i : Nat} (meet : orbit x i = orbit y i)
    (before_x : ∀ j < i, orbit x j ≠ t)
    (before_y : ∀ j < i, orbit y j ≠ t) (j : Nat) :
    orbit x j = t ↔ orbit y j = t := by
  by_cases h : j < i
  · simp [before_x j h, before_y j h]
  · rw [same_tail meet (by omega : i ≤ j)]

theorem fusion {x y t i : Nat} (meet : orbit x i = orbit y i)
    (before_x : ∀ j < i, orbit x j ≠ t)
    (before_y : ∀ j < i, orbit y j ≠ t) (octave : x.log2 = y.log2) :
    g t x = g t y := by
  simp only [g, budget, octave, fusion_hits meet before_x before_y]

-- Even the fastest possible descent cannot lose more than one bit per step.
theorem descent_bound (x i : Nat) : x ≤ 2 ^ i * orbit x i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have h : orbit x i ≤ 2 * step (orbit x i) := by
      unfold step
      split <;> omega
    rw [Nat.pow_succ, Nat.mul_assoc, orbit]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)

theorem no_early_hit {x t i : Nat} (far : 2 ^ i * t < x) :
    ∀ j < i, orbit x j ≠ t := by
  intro j hj hit
  have h := descent_bound x j
  rw [hit] at h
  have le : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hj)
  exact Nat.not_lt_of_ge (Nat.le_trans h (Nat.mul_le_mul_right _ le)) far

def shortcut (n : Nat) := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def fast (x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => shortcut (fast x i)

def oddCount (x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => oddCount x i + fast x i % 2

theorem step_cost (x : Nat) : orbit x (x % 2 + 1) = shortcut x := by
  by_cases h : x % 2 = 0
  · simp [orbit, step, shortcut, h]
  · have h1 : x % 2 = 1 := by omega
    have h2 : (3 * x + 1) % 2 = 0 := by omega
    simp [orbit, step, shortcut, h1, h2]

theorem counted_path (x S : Nat) : orbit x (oddCount x S + S) = fast x S := by
  induction S with
  | zero => rfl
  | succ S ih =>
    rw [oddCount, show oddCount x S + fast x S % 2 + (S + 1) =
      oddCount x S + S + (fast x S % 2 + 1) by omega, append, ih, step_cost, fast]

theorem fast_descent_bound (x S : Nat) : x ≤ 2 ^ S * fast x S := by
  induction S with
  | zero => simp [fast]
  | succ S ih =>
    have h : fast x S ≤ 2 * shortcut (fast x S) := by
      unfold shortcut
      split <;> omega
    rw [Nat.pow_succ, Nat.mul_assoc, fast]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)

-- Include the intermediate odd expansions when excluding an early hit.
theorem fast_no_early_hit {x t S : Nat} (far : 2 ^ S * t < x) :
    ∀ j < oddCount x S + S, orbit x j ≠ t := by
  induction S with
  | zero => simp [oddCount]
  | succ S ih =>
    have mono : 2 ^ S * t ≤ 2 ^ (S + 1) * t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have gt : t < fast x S := by
      apply Nat.lt_of_not_ge
      intro h
      have le := Nat.mul_le_mul_left (2 ^ S) (show fast x S ≤ t by omega)
      have hx := fast_descent_bound x S
      omega
    intro j hj hit
    rw [oddCount] at hj
    by_cases early : j < oddCount x S + S
    · exact ih (by omega) j early hit
    by_cases at_start : j = oddCount x S + S
    · rw [at_start, counted_path] at hit
      omega
    have odd : fast x S % 2 = 1 := by omega
    rw [show j = oddCount x S + S + 1 by omega, orbit, counted_path, step,
      if_neg (by omega : fast x S % 2 ≠ 0)] at hit
    omega

-- Equal shortcut endpoints alone do not guarantee equal ordinary clocks.
-- Equal odd counts supply the additional synchronization.
theorem counted_fusion {x y t S : Nat} (meet : fast x S = fast y S)
    (counts : oddCount x S = oddCount y S) (octave : x.log2 = y.log2)
    (far_x : 2 ^ S * t < x) (far_y : 2 ^ S * t < y) : g t x = g t y := by
  have hy := fast_no_early_hit far_y
  rw [← counts] at hy
  apply fusion _ (fast_no_early_hit far_x) hy octave
  rw [counted_path, counts, counted_path, meet]

-- The affine constant, cleared of denominators, grows by at most
-- 2^(k+S) across S shortcut steps with k odd inputs.
theorem affine_upper (x S : Nat) :
    fast x S * 2^S ≤ 3^(oddCount x S) * x + 2^(oddCount x S + S) := by
  induction S with
  | zero => simp [fast, oddCount]
  | succ S ih =>
    rw [fast, shortcut, oddCount]
    split
    · next ev =>
      rw [ev, Nat.add_zero (oddCount x S), Nat.pow_succ 2 S, ← Nat.add_assoc,
        Nat.pow_succ 2 (oddCount x S + S), Nat.mul_comm (2^S) 2,
        ← Nat.mul_assoc]
      have h := Nat.mul_le_mul_right (2^S) (show fast x S / 2 * 2 ≤ fast x S by omega)
      omega
    · next ne =>
      have odd : fast x S % 2 = 1 := by omega
      have he : (3 * fast x S + 1) / 2 * 2 = 3 * fast x S + 1 := by omega
      have small : 2^S ≤ 2^(oddCount x S + S) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [odd, Nat.pow_succ 2 S, Nat.mul_comm (2^S) 2, ← Nat.mul_assoc, he,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3, Nat.pow_succ 3,
        Nat.mul_comm (3 ^ oddCount x S) 3, Nat.mul_assoc 3,
        show oddCount x S + 1 + (S + 1) = (oddCount x S + S) + 2 by omega,
        Nat.pow_add]
      omega

-- 3^200 ≤ 2^317 gives a small, exact integer margin.
set_option exponentiation.threshold 320 in
theorem slope_slack {k S : Nat} (large : 200 ≤ k) (lo : 199 * k ≤ 100 * S) :
    3^k * 2^(2*k/5+1) ≤ 2^S := by
  apply Nat.le_of_not_lt
  intro h
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide : 200 ≠ 0))
  rw [Nat.mul_pow, ← Nat.pow_mul 3, Nat.mul_comm k 200, Nat.pow_mul 3,
    ← Nat.pow_mul 2 (2*k/5+1), ← Nat.pow_mul 2 S]
  calc
    _ ≤ (2^317)^k * 2^((2*k/5+1)*200) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^200 ≤ 2^317) k)
    _ ≤ 2^(S*200) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bit_drop {x S k : Nat} (count : oddCount x S = k)
    (large : 200 ≤ k) (lo : 199 * k ≤ 100 * S) (room : 2^(2*k) ≤ x) :
    (fast x S).log2 + 2*k/5 ≤ x.log2 := by
  have pos : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) room
  have ypos : fast x S ≠ 0 := by
    intro hz
    have h := fast_descent_bound x S
    rw [hz, Nat.mul_zero] at h
    omega
  have aff := affine_upper x S
  rw [count] at aff
  let d := 2*k/5
  have main : (3^k * x) * 2^(d+1) ≤ 2^S * x := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right x (slope_slack large lo)
  have extra : 2^(k+S) * 2^(d+1) ≤ 2^S * x := by
    rw [← Nat.pow_add, show k+S+(d+1) = S+(k+d+1) by omega, Nat.pow_add]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega)) room
  have h := Nat.mul_le_mul_right (2^(d+1)) aff
  rw [Nat.add_mul] at h
  have h2 : fast x S * 2^d ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := S))
    rw [Nat.mul_comm (fast x S) (2^S), Nat.mul_assoc, Nat.pow_succ 2 d,
      ← Nat.mul_assoc (fast x S)] at h
    rw [← Nat.mul_assoc (2^S) x 2]
    rw [Nat.pow_succ 2 d] at main extra
    omega
  apply (Nat.le_log2 (by omega : x ≠ 0)).mpr
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ((Nat.le_log2 ypos).mp (Nat.le_refl _))) h2

theorem central_transfer {x S k t : Nat} (count : oddCount x S = k)
    (large : 200 ≤ k) (lo : 199 * k ≤ 100 * S) (hi : 100 * S ≤ 201 * k)
    (room : 2^(2*k) ≤ x) (cert : g t (fast x S) = 1) : g t x = 1 := by
  have path := counted_path x S
  rw [count] at path
  exact deadline_transfer path (bit_drop count large lo room) (by omega) hi cert

-- Two distinct destinations which both lead to 1 but never visit each other.
private def smallCycle (x : Nat) := x = 1 ∨ x = 2 ∨ x = 4

private theorem stays_small (x i : Nat) (h : smallCycle x) :
    smallCycle (orbit x i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [orbit]
    rcases ih with h | h | h <;> rw [h] <;> simp [smallCycle, step]

theorem separate_targets (i : Nat) :
    orbit 5 i ≠ 85 ∧ orbit 85 i ≠ 5 := by
  by_cases hi : i < 9
  · have h : ∀ j : Nat, j < 9 → orbit 5 j ≠ 85 ∧ orbit 85 j ≠ 5 := by decide
    exact h i hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ i by omega)
    rw [append, append]
    have a := stays_small (orbit 5 9) j (by unfold smallCycle; decide)
    have b := stays_small (orbit 85 9) j (by unfold smallCycle; decide)
    unfold smallCycle at a b
    omega

/- A successful start and a nearby start that misses its deadline.
   If the two paths meet, either the meeting is before the certified hit,
   or it takes place in the 1-4-2 cycle. The two cases give different
   bounds, with no assumption about whether other starts reach 1. -/
def Arrives (x b : Nat) : Prop := ∃ i ≤ b, orbit x i = 1

theorem meeting_delay {x y i j b w : Nat} (success : Arrives x b)
    (meet : orbit x i = orbit y j) (lag : j ≤ i + w) (stop : j ≤ b + w) :
    Arrives y (b + w + 2) := by
  obtain ⟨r, hr, hit⟩ := success
  by_cases earlier : i ≤ r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le earlier
    rw [append, meet] at hit
    exact ⟨j + d, by omega, by rw [append, hit]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ i by omega)
    rw [append, hit] at meet
    have h := stays_small 1 d (Or.inl rfl)
    rw [meet] at h
    rcases h with h | h | h
    · exact ⟨j, by omega, h⟩
    · exact ⟨j+1, by omega, by rw [append, h]; decide⟩
    · exact ⟨j+2, by omega, by rw [append, h]; decide⟩

-- The initially successful path may be followed for any amount of time.
-- Only the meeting time on the other path is bounded in this version.
theorem meeting_by {x y i j b t : Nat} (success : Arrives x b)
    (meet : orbit x i = orbit y j) (stop : j ≤ t) :
    Arrives y (b + t + 2) :=
  meeting_delay success meet (by omega) (by omega)

def Late (y b w : Nat) : Prop :=
  (¬ Arrives y b) ∧ Arrives y (b + w + 2)

theorem classified_loss {x y i j w : Nat} (same : x.log2 = y.log2)
    (good : g 1 x = 1) (bad : g 1 y = 0)
    (meet : orbit x i = orbit y j) (lag : j ≤ i + w)
    (stop : j ≤ budget y + w) : Late y (budget y) w := by
  have ok : Arrives x (budget y) := by
    have h : Arrives x (budget x) := g_eq_one.mp good
    rwa [show budget y = budget x by simp [budget, same]]
  refine ⟨?_, meeting_delay ok meet lag stop⟩
  intro hit
  have yes : g 1 y = 1 := g_eq_one.mpr hit
  omega

-- The conclusion for 1 would fail if transferred verbatim to target 5.
theorem five_example :
    g 5 5 = 1 ∧ orbit 5 1 = orbit 85 5 ∧ ∀ j, orbit 85 j ≠ 5 :=
  ⟨g_eq_one.mpr ⟨0, Nat.zero_le _, rfl⟩, by decide, fun j => (separate_targets j).2⟩

/- Integer version of the clock strip in LateHits.md, for D = 8.
   The constants below come from integer rounding, without real logarithms. -/
theorem affine_lower (x S : Nat) :
    3^(oddCount x S) * x ≤ fast x S * 2^S := by
  induction S with
  | zero => simp [fast, oddCount]
  | succ S ih =>
    rw [fast, shortcut, oddCount]
    split
    · next ev =>
      have h : fast x S / 2 * 2 = fast x S := by omega
      rw [ev, Nat.add_zero (oddCount x S), Nat.pow_succ 2 S,
        Nat.mul_comm (2^S) 2, ← Nat.mul_assoc, h]
      exact ih
    · next ne =>
      have odd : fast x S % 2 = 1 := by omega
      have he : (3 * fast x S + 1) / 2 * 2 = 3 * fast x S + 1 := by omega
      rw [odd, Nat.pow_succ 2 S, Nat.mul_comm (2^S) 2, ← Nat.mul_assoc, he,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3, Nat.pow_succ 3,
        Nat.mul_comm (3 ^ oddCount x S) 3, Nat.mul_assoc 3]
      exact Nat.le_trans (Nat.mul_le_mul_left 3 ih) (Nat.le_add_right _ _)

private theorem pow_bounds {a : Nat} (ha : 0 < a) :
    2^a.log2 ≤ a ∧ a < 2^(a.log2+1) := by
  exact ⟨(Nat.le_log2 (by omega : a ≠ 0)).mp (Nat.le_refl _), Nat.lt_of_not_ge fun e =>
    Nat.not_succ_le_self _ ((Nat.le_log2 (by omega : a ≠ 0)).mpr e)⟩

private theorem exponent_lt {a b : Nat} (h : (2:Nat)^a < 2^b) : a < b := by
  exact Nat.lt_of_not_ge fun e => Nat.not_le_of_lt h (Nat.pow_le_pow_right (by decide) e)

theorem log_band {x S k : Nat} (count : oddCount x S = k)
    (far : 2^S ≤ x) :
    (3^k).log2 + x.log2 ≤ (fast x S).log2 + S ∧
    (fast x S).log2 + S ≤ (3^k).log2 + x.log2 + 2 := by
  have xp : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) far
  have yp : 0 < fast x S := by
    have h := fast_descent_bound x S
    apply Nat.pos_of_ne_zero
    intro he
    rw [show fast x S = 0 by omega, Nat.mul_zero] at h
    omega
  obtain ⟨pl, pu⟩ := pow_bounds (Nat.pow_pos (by decide : 0 < 3) (n := k))
  obtain ⟨xl, xu⟩ := pow_bounds xp
  obtain ⟨yl, yu⟩ := pow_bounds yp
  have lo := affine_lower x S
  have hi := affine_upper x S
  rw [count] at lo hi
  have e : 2^(k+S) ≤ 3^k * x := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) far
  have h1 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul pl xl) lo)
    (Nat.mul_lt_mul_of_pos_right yu (Nat.pow_pos (by decide : 0 < 2)))
  rw [← Nat.pow_add, ← Nat.pow_add] at h1
  have h2 : fast x S * 2^S < (2^((3^k).log2+1) * 2^(x.log2+1)) * 2 := by
    have p := Nat.mul_lt_mul_of_pos_right pu xp
    have q := Nat.mul_lt_mul_of_pos_left xu (Nat.pow_pos (by decide : 0 < 2)
      (n := (3^k).log2+1))
    omega
  have h3 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^S) yl) h2
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ] at h3
  have := exponent_lt h1
  have := exponent_lt h3
  omega

def First (x t r : Nat) : Prop := orbit x r = t ∧ ∀ i < r, orbit x i ≠ t

theorem clock_strip {x S k t r w : Nat} (count : oddCount x S = k)
    (far : 2^S ≤ x) (hit : First x t r)
    (late : budget x ≤ r) (near : r ≤ budget x + w) :
    ∃ z, First (fast x S) t z ∧
      budget (fast x S) + 7*S ≤ z + k + 8*(3^k).log2 + 16 ∧
      z + k + 8*(3^k).log2 ≤ budget (fast x S) + 7*S + w := by
  have few : oddCount x S ≤ S := by
    clear count far
    induction S with
    | zero => simp [oddCount]
    | succ S ih => rw [oddCount]; omega
  have hS := (Nat.le_log2 (by have := Nat.pow_pos (by decide : 0 < 2) (n := S)
                              omega : x ≠ 0)).mpr far
  have enough : k+S ≤ r := by unfold budget at late; omega
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le enough
  have path := counted_path x S
  rw [count] at path
  refine ⟨z, ?_, ?_⟩
  · constructor
    · rw [← path, ← append]
      exact hit.1
    · intro i lt
      rw [← path, ← append]
      exact hit.2 _ (by omega)
  · have h := log_band count far
    unfold budget at *
    omega

/- Exact finite separation rule used in the sample and the exhaustive
   check. A path starting at x ≥ 4 must pass 4 and 2 before its first 1. -/
def MeetBy (x y T : Nat) : Prop :=
  ∃ i j, i ≤ T ∧ j ≤ T ∧ orbit x i = orbit y j

private theorem cycle_prefix {x a z : Nat} (big : 4 ≤ x)
    (hit : First x 1 a) (hz : smallCycle z) (notOne : z ≠ 1) :
    ∃ i, i < a ∧ orbit x i = z := by
  have h := hit.1
  cases a with
  | zero => change x = 1 at h; omega
  | succ a =>
    have two : orbit x a = 2 := by
      rw [orbit, step] at h
      split at h <;> omega
    rcases hz with one | two' | four
    · contradiction
    · exact ⟨a, by omega, two.trans two'.symm⟩
    · cases a with
      | zero => change x = 2 at two; omega
      | succ a =>
        rw [orbit, step] at two
        refine ⟨a, by omega, ?_⟩
        split at two <;> omega

theorem endpoint_rule {x y a T : Nat} (big : 4 ≤ x) (hit : First x 1 a)
    (fastEnough : a ≤ T) (late : ¬ Arrives y T) :
    MeetBy x y T ↔ ∃ r, r < a ∧ orbit x r = orbit y T := by
  constructor
  · rintro ⟨i, j, _, hj, eq⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have endEq : orbit x (i+d) = orbit y (j+d) := by rw [append, eq, ← append]
    by_cases h : i+d < a
    · exact ⟨i+d, h, endEq⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show a ≤ i+d by omega)
      rw [hk, append, hit.1] at endEq
      have cyc := stays_small 1 k (Or.inl rfl)
      rw [endEq] at cyc
      exact cycle_prefix big hit cyc (fun e => late ⟨j+d, Nat.le_refl _, e⟩)
  · rintro ⟨r, hr, eq⟩
    exact ⟨r, T, by omega, Nat.le_refl _, eq⟩

theorem aligned_rule {x y a b T : Nat} (big : 4 ≤ x)
    (hx : First x 1 a) (hy : First y 1 b) (fastEnough : a ≤ T) (late : T < b) :
    MeetBy x y T ↔ b-T ≤ a ∧ orbit x (a-(b-T)) = orbit y T := by
  have no : ¬ Arrives y T := by
    rintro ⟨j,hj,eq⟩
    exact hy.2 j (by omega) eq
  rw [endpoint_rule big hx fastEnough no]
  constructor
  · rintro ⟨r, hr, eq⟩
    have oneX : orbit x (r+(b-T)) = 1 := by
      rw [append, eq, ← append, show T+(b-T) = b by omega, hy.1]
    have oneY : orbit y (T+(a-r)) = 1 := by
      rw [append, ← eq, ← append, show r+(a-r) = a by omega, hx.1]
    have ha : a ≤ r+(b-T) := Nat.le_of_not_gt (fun h => hx.2 _ h oneX)
    have hb : b ≤ T+(a-r) := Nat.le_of_not_gt (fun h => hy.2 _ h oneY)
    exact ⟨by omega, by rw [show a-(b-T) = r by omega, eq]⟩
  · rintro ⟨_, eq⟩
    exact ⟨a-(b-T), by omega, eq⟩

theorem cutoff_rule {x y a T : Nat} (big : 4 ≤ x) (hx : First x 1 a)
    (fastEnough : a ≤ T) (late : ¬ Arrives y (T+a)) :
    ¬ MeetBy x y T := by
  have no : ¬ Arrives y T := by
    rintro ⟨j,hj,eq⟩
    exact late ⟨j,by omega,eq⟩
  rw [endpoint_rule big hx fastEnough no]
  rintro ⟨r, hr, eq⟩
  have h : orbit y (T+(a-r)) = 1 := by
    rw [append, ← eq, ← append, show r+(a-r) = a by omega, hx.1]
  exact late ⟨T+(a-r), by omega, h⟩

#print axioms endpoint_rule
#print axioms aligned_rule
#print axioms cutoff_rule

#print axioms clock_strip
#print axioms classified_loss
#print axioms meeting_by
#print axioms five_example
#print axioms separate_targets
#print axioms central_transfer
#print axioms deadline_transfer
#print axioms dyadic_lift
#print axioms counted_fusion

end Climb.Deadline
