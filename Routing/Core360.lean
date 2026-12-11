/- Adapted from Rahil Banthia, Level/Route/Defs.lean and Reach.lean
   (2026, Apache-2.0). Modified for 66 inverse steps and diagonal coverage. -/
import Growth
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

open Finset
open scoped Pointwise

namespace Route360

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1600000

def w (n : ℕ) : ℕ := (n + (65536*724*256-1)) / (65536*724*256)
def width (n : ℕ) : ℕ := 293888 * w n
def bits (n : ℕ) : ℕ := width n * 65536 + 63
def rows (n : ℕ) : ℕ := (65536+63)*(257*w n+1)
def extra : ℕ := 2 * 3^66 + 1000
def cost (n : ℕ) : ℕ := rows n + extra
def period : ℕ := 2 * 3 ^ 66
def Q : ℤ := 3 ^ 67
def P (n : ℕ) : ℕ := 3 ^ (n - 1)
instance (n : ℕ) : NeZero (P n) := ⟨by unfold P; positivity⟩

def Valid (n : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 < 4 * n ∧ 0 < b 64 ∧ ∀ j < 64, b (j + 1) < b j

def tail (b : ℕ → ℕ) : ℤ :=
  (∑ j ∈ range 64, (3 : ℤ) ^ (j + 1) * 2 ^ b (j + 1)) + 3 ^ 65

def H (b : ℕ → ℕ) : ℤ := 2 ^ b 0 + tail b
def base (n : ℕ) (z y : ℤ) : ℤ := 2 ^ (4 * n) * z - 3 ^ 66 * y

noncomputable def shifts (n : ℕ) (z y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter (fun t => ∃ (b : ℕ → ℕ) (v : ℤ),
    Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t)

theorem mem_shifts {n : ℕ} {z y : ℤ} {t : ZMod (P n)} :
    t ∈ shifts n z y ↔ ∃ (b : ℕ → ℕ) (v : ℤ),
      Valid n b ∧ base n z y - H b = Q * v ∧ (v : ZMod (P n)) = t := by
  classical
  simp [shifts]


def Size (n : ℕ) : Prop := 2^121 ≤ n ∧ n ≤ 2^182

def Covers (n : ℕ) : Prop :=
  ∀ z y : ℤ, ¬ (3 : ℤ) ∣ z →
    (2^53-1)*P n ≤ 2^53 * (cost n • shifts n z y - cost n • shifts n z y).card

theorem cost_pos (n : ℕ) : 0 < cost n := by unfold cost extra; positivity

theorem cost_le {n : ℕ} (hs : Size n) : 704 * cost n ≤ n := by
  have hw : w n * (65536*724*256) ≤ n + (65536*724*256-1) := Nat.div_mul_le_self _ _
  have hn := hs.1
  unfold cost rows extra
  generalize w n = t at hw ⊢
  norm_num at hw hn ⊢
  linarith only [hw, hn]

theorem bits_room {n : ℕ} (hs : Size n) : bits n + extra + period + 71 < 4*n := by
  have := hs.1
  unfold bits width extra period w
  omega

theorem w_min {n : ℕ} (hs : Size n) : 2^87 ≤ w n := by
  have := hs.1
  unfold w
  omega

theorem modulus_le {n : ℕ} (_hs : Size n) : P n ≤ 2^(293888*w n*65536) := by
  have hn : n-1 ≤ 724*(256*w n*65536) := by unfold w; omega
  unfold P
  calc
    _ ≤ (3:ℕ)^(724*(256*w n*65536)) := Nat.pow_le_pow_right (by decide) hn
    _ = (3^724)^(256*w n*65536) := pow_mul _ _ _
    _ ≤ (2^1148)^(256*w n*65536) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul, show 1148*(256*w n*65536) = 293888*w n*65536 by omega]

-- Definitionally the accelerated map in CollatzPosDens.Definitions.
def accel (n : ℕ) : ℕ := (3*n+1) / 2 ^ padicValNat 2 (3*n+1)

def PeriodicAt (n : ℕ) (f : ℤ → Prop) : Prop :=
  ∀ a b : ℤ, a ≡ b [ZMOD (3 : ℤ) ^ n] → (f a ↔ f b)

def Routes (q : ℕ) (a : ℤ) (i : ℕ) (x : ℤ) : Prop :=
  ∀ u : ℕ, Odd u → (u : ℤ) ≡ x [ZMOD (3 : ℤ) ^ (q + 66 * i)] →
    ∃ t : ℕ, Odd t ∧ accel^[66 * i] t = u ∧ (t : ℤ) ≡ a [ZMOD (3 : ℤ) ^ q] ∧
      2 ^ (100000 * i) * u ≤ t ∧ t ≤ 2 ^ (4 * i * (q + 66 * i)) * u

theorem routes_per (q : ℕ) (a : ℤ) (i : ℕ) : PeriodicAt (q + 66 * i) (Routes q a i) := by
  intro x y he
  exact ⟨fun h u ho hu => h u ho (hu.trans he.symm), fun h u ho hu => h u ho (hu.trans he)⟩

def Link (n : ℕ) (p r : ℤ → Prop) : Prop :=
  ∀ (z y : ℤ), ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ y →
    ∀ (u t : ZMod (P n)), t ∈ shifts n z y →
      p (y + 3 * (((2 : ZMod (P n)) ^ (4 * n) * u + t).val : ℤ)) → r (z + Q * (u.val : ℤ))

def AllRoutes (q i : ℕ) : Prop :=
  ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → Routes q a i 1

end Route360
