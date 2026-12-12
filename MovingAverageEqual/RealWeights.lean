import Memory
import Mathlib.Data.List.Forall2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stability of the real-valued window test

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
Weights are indexed from newest to oldest. No ordering among them is needed.
-/

noncomputable section
namespace EqualSmooth

def tol (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 1))

structure Chart (m : ℕ) where
  w : ℕ → ℝ
  band : ∀ i, |w i - 1| ≤ 1 / (8 * ((m : ℝ) + 2))

def dot (w : ℕ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => w 0 * x + dot (fun i => w (i+1)) xs

def pass {m : ℕ} (C : Chart m) (xs : List ℝ) : Prop :=
  m+1 ≤ xs.length → dot C.w (xs.take (m+1)) ≤ (m:ℝ)+2+1/2

instance {m : ℕ} (C : Chart m) (xs : List ℝ) : Decidable (pass C xs) := by
  unfold pass
  infer_instance

private def rad (m : ℕ) : ℝ := 1 / (8 * ((m : ℝ) + 2))

variable {m : ℕ}

theorem tol_pos (m : ℕ) : 0 < tol m := by
  unfold tol
  positivity

private theorem rad_pos (m : ℕ) : 0 < rad m := by
  unfold rad
  positivity

private theorem rad_lt (m : ℕ) : rad m < 1 := by
  unfold rad
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private def Chart.shift (C : Chart m) : Chart m :=
  ⟨fun i => C.w (i+1), fun i => C.band (i+1)⟩

private theorem Chart.weights (C : Chart m) (i : ℕ) :
    1 - rad m ≤ C.w i ∧ C.w i ≤ 1 + rad m := by
  have h : |C.w i - 1| ≤ rad m := C.band i
  rw [abs_le] at h
  constructor <;> linarith

theorem Chart.positive (C : Chart m) (i : ℕ) : 0 < C.w i := by
  linarith [(C.weights i).1, rad_lt m]

private theorem dot_down (C : Chart m) (n : ℕ) {xs ys : List ℝ}
    (h : List.Forall₂ (· ≤ ·) xs ys) :
    dot C.w (xs.take n) ≤ dot C.w (ys.take n) := by
  induction h generalizing C n with
  | nil => simp [dot]
  | cons hab _ ih =>
    cases n with
    | zero => simp [dot]
    | succ n =>
      rw [List.take_succ_cons, List.take_succ_cons, dot, dot]
      exact add_le_add (mul_le_mul_of_nonneg_left hab (C.positive 0).le) (ih C.shift n)

theorem pass_down (C : Chart m) {xs ys : List ℝ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    pass C ys → pass C xs := by
  intro hp hl
  exact (dot_down C _ h).trans (hp (h.length_eq ▸ hl))

private theorem tol_total (m : ℕ) : ((m : ℝ)+1) * tol m = 1/4 := by
  unfold tol
  field_simp
  ring

private theorem rad_total (m : ℕ) : rad m * ((m:ℝ)+2) = 1/8 := by
  unfold rad
  field_simp
  ring

private theorem rad_small (m : ℕ) : rad m ≤ 1/16 := by
  unfold rad
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem upper_slack (m : ℕ) :
    (1+rad m) * ((m:ℝ)+2+1/4) ≤ (m:ℝ)+2+1/2 := by
  linarith [rad_total m, rad_small m]

private theorem lower_slack (m : ℕ) :
    (m:ℝ)+2+1/2 < (1-rad m)*((m:ℝ)+3) - (1+rad m)*(1/4) := by
  linarith [rad_total m, rad_small m]

private theorem dot_low_bound (C : Chart m) (xs : List ℝ)
    (h : ∀ x ∈ xs, x ≤ 1 + tol m) :
    dot C.w xs ≤ (1+rad m) * ((xs.length:ℝ) * (1 + tol m)) := by
  induction xs generalizing C with
  | nil => simp [dot]
  | cons x xs ih =>
    have ih' := ih C.shift (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := mul_le_mul_of_nonneg_left (h x (by simp)) (C.positive 0).le
    have hw := mul_le_mul_of_nonneg_right (C.weights 0).2 (show 0 ≤ 1 + tol m by
      linarith [tol_pos m])
    simp only [dot, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [Chart.shift] at ih'
    linarith only [ih', hx, hw]

theorem pass_low (C : Chart m) (xs : List ℝ)
    (h : ∀ x ∈ xs.take (m+1), x ≤ 1 + tol m) : pass C xs := by
  intro hl
  have hh := dot_low_bound C _ h
  rw [List.length_take, Nat.min_eq_left hl, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    tol_total] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)+1+1/4 ≤ (m:ℝ)+2+1/4)
    (by linarith [rad_pos m])).trans (upper_slack m))

/- A coordinate error costs at most (1 + rad) * tol, including for a label zero.
Separating the error term before bounding the weighted label sum lets the labels
be arbitrary naturals, without an alphabet hypothesis. -/
private theorem envelope (C : Chart m) {xs : List ℝ} {ys : List ℕ}
    (h : List.Forall₂ (fun x (y : ℕ) => |x - (y : ℝ)| ≤ tol m) xs ys) :
    (1-rad m) * (ys.sum:ℝ) - (1+rad m)*((xs.length:ℝ)*tol m) ≤ dot C.w xs ∧
    dot C.w xs ≤ (1+rad m)*((ys.sum:ℝ)+(xs.length:ℝ)*tol m) := by
  induction h generalizing C with
  | nil => simp [dot]
  | @cons x y xs ys h _ ih =>
    have ih' := ih C.shift
    have hx := abs_le.mp h
    have h1 := mul_le_mul_of_nonneg_left hx.1 (C.positive 0).le
    have h2 := mul_le_mul_of_nonneg_left hx.2 (C.positive 0).le
    have h3 := mul_le_mul_of_nonneg_right (C.weights 0).1 (Nat.cast_nonneg (α:=ℝ) y)
    have h4 := mul_le_mul_of_nonneg_right (C.weights 0).2 (Nat.cast_nonneg (α:=ℝ) y)
    have h5 := mul_le_mul_of_nonneg_right (C.weights 0).2 (tol_pos m).le
    simp only [dot, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [Chart.shift] at ih'
    constructor <;> linarith only [ih'.1, ih'.2, h1, h2, h3, h4, h5]

theorem dot_discrete (C : Chart m) {xs : List ℝ} {ys : List ℕ}
    (hl : xs.length = m+1)
    (h : List.Forall₂ (fun x (y : ℕ) => |x - (y : ℝ)| ≤ tol m) xs ys) :
    dot C.w xs ≤ (m:ℝ)+2+1/2 ↔ ys.sum ≤ m+2 := by
  have he := envelope C h
  rw [hl, Nat.cast_add, Nat.cast_one, tol_total] at he
  constructor
  · intro hp
    by_contra hs
    have hn : m+3 ≤ ys.sum := by omega
    have hr : (m:ℝ)+3 ≤ (ys.sum:ℝ) := by exact_mod_cast hn
    have hw := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (rad_lt m).le)
    linarith only [hw, he.1, hp, lower_slack m]
  · intro hs
    have hr : (ys.sum:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast hs
    have hw := mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 1 + rad m by linarith [rad_pos m])
    linarith only [hw, he.2, upper_slack m]

/-- Small bounded perturbations of the labels preserve the window test exactly. -/
theorem pass_discrete (C : Chart m) (_hm : 2 ≤ m) (xs : List ℝ) (ys : List ℕ) (a : ℕ)
    (z : ℝ) (hz : |z| ≤ tol m)
    (h : List.Forall₂ (fun x (y : ℕ) => |x - (y:ℝ)| ≤ tol m) (xs.take m) (ys.take m)) :
    pass C (((a:ℝ)+z)::xs) ↔ EqualProcess.ok m a ys := by
  have hlen := h.length_eq
  simp only [List.length_take] at hlen
  have equiv : m ≤ xs.length ↔ m ≤ ys.length := by omega
  have g : List.Forall₂ (fun x (y : ℕ) => |x - (y:ℝ)| ≤ tol m)
      (((a:ℝ)+z)::xs.take m) (a::ys.take m) := .cons (by simpa using hz) h
  simp only [pass, EqualProcess.ok, List.length_cons, List.take_succ_cons,
    Nat.succ_le_succ_iff, ← equiv]
  apply imp_congr_right
  intro hl
  exact dot_discrete C (xs := ((a:ℝ)+z)::xs.take m) (by simp [Nat.min_eq_left hl]) g

end EqualSmooth
