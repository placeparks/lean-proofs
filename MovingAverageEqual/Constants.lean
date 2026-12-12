import RealWeights

/-! # Reading the count comparisons as real ratios

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/
noncomputable section
namespace EqualSmooth
open EqualProcess

def loss (m : ℕ) : ℝ := tri m / (10:ℝ)^(2*m)
def v (m : ℕ) : ℝ := 1/2 - 33 * loss m
def u (m : ℕ) : ℝ := 1/2 - 29/2 * loss m
def delta (m : ℕ) : ℝ := 17 * loss m

theorem loss_pos (m : ℕ) (hm : 2 ≤ m) : 0 < loss m := by
  have h := tri_double m hm
  have : 0 < tri m := by omega
  unfold loss
  positivity

theorem ref_real (m : ℕ) (hm : 2 ≤ m) :
    (q m (2*m+1) : ℝ) < 20 * v m * q m (2*m) := by
  have h : (10:ℝ)^(2*m) * q m (2*m+1) + 660 * ((tri m : ℝ) * q m (2*m)) <
      10 * ((10:ℝ)^(2*m) * q m (2*m)) := by exact_mod_cast reference m hm
  unfold v loss
  field_simp
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [h]

theorem v_pos (m : ℕ) (hm : 2 ≤ m) : 0 < v m := by
  by_contra! h
  have hh := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 20) h) (Nat.cast_nonneg (α := ℝ) (q m (2*m)))
  exact (not_lt_of_ge (hh.trans (Nat.cast_nonneg _))) (ref_real m hm)

theorem u_pos (m : ℕ) (hm : 2 ≤ m) : 0 < u m := by
  have h := v_pos m hm
  unfold u
  unfold v at h
  linarith [loss_pos m hm]

theorem u_le (m : ℕ) (hm : 2 ≤ m) : u m ≤ 1 := by
  unfold u
  linarith [loss_pos m hm]

theorem delta_pos (m : ℕ) (hm : 2 ≤ m) : 0 < delta m := by
  unfold delta
  exact mul_pos (by norm_num) (loss_pos m hm)

theorem gap (m : ℕ) (hm : 2 ≤ m) : v m + delta m < u m := by
  unfold v delta u
  linarith [loss_pos m hm]

private theorem ratio (m a b : ℕ)
    (h : 10 * (10^(2*m) * a) ≤ 10^(2*m) * b + 290 * (tri m * a)) :
    20 * u m * a ≤ (b : ℝ) := by
  have hl : 10 * ((10:ℝ)^(2*m) * a) ≤ 10^(2*m) * (b:ℝ) + 290 * ((tri m:ℝ) * a) := by
    exact_mod_cast h
  unfold u loss
  field_simp
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hl]

theorem short_real (m n : ℕ) (hm : 2 ≤ m) (hn : 2*m+1 ≤ n) :
    20 * u m * q m n ≤ (q m (n+1) : ℝ) := by
  have h := (later_free m (n-2*m) hm (by omega)).2
  rw [show 2*m+(n-2*m) = n by omega] at h
  exact ratio _ _ _ h

theorem long_real (m n : ℕ) (xs : List ℕ) (hm : 2 ≤ m) (hn : 3*m+1 ≤ n)
    (ha : alphabet m xs) :
    20 * u m * follow m n xs ≤ (follow m (n+1) xs : ℝ) :=
  ratio _ _ _ (memory_bound m n xs hm hn ha)

end EqualSmooth
