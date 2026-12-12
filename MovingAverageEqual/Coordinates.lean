import RealWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Every coordinate can change the decision

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Choose the coordinate by the length of the prefix. Place a single high
label at the first remaining position and zeros everywhere else. At the
chosen coordinate the switch 0 → 1 causes an alarm for every allowed
noise vector. We also prove invariance of every pass decision under
normalization of the chart.
-/

noncomputable section
namespace EqualSmooth
variable {m : ℕ} (C : Chart m)

def totalWeight : ℝ := ∑ i ∈ Finset.range (m+1), C.w i

theorem totalWeight_pos : 0 < totalWeight C := by
  unfold totalWeight
  rw [Finset.sum_range_succ]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (C.positive i).le)
    (C.positive m)

theorem normalized_weights :
    (∀ i, 0 < C.w i / totalWeight C) ∧
    (∑ i ∈ Finset.range (m+1), C.w i / totalWeight C) = 1 := by
  refine ⟨fun i => div_pos (C.positive i) (totalWeight_pos C), ?_⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (totalWeight_pos C).ne'

private theorem dot_div (w : ℕ → ℝ) (xs : List ℝ) (d : ℝ) :
    dot (fun i => w i / d) xs = dot w xs / d := by
  induction xs generalizing w with
  | nil => simp [dot]
  | cons x xs ih =>
    rw [dot, dot, ih (fun i => w (i+1))]
    ring

/-- The same test, with weights summing to one. -/
theorem normalized_pass (xs : List ℝ) :
    pass C xs ↔ (m+1 ≤ xs.length →
      dot (fun i => C.w i / totalWeight C) (xs.take (m+1)) ≤
        ((m:ℝ)+2+1/2) / totalWeight C) := by
  rw [dot_div, div_le_div_iff_of_pos_right (totalWeight_pos C)]
  rfl

def closeLabels (m : ℕ) (xs : List ℝ) (ys : List ℕ) : Prop :=
  List.Forall₂ (fun x (y:ℕ) => |x - (y:ℝ)| ≤ tol m) xs ys

private theorem at_slot {xs ys : List ℕ} {us vs : List ℝ}
    (hx : closeLabels m us xs) (hy : closeLabels m vs ys)
    (hl : xs.length + ys.length = m) (a : ℕ) (z : ℝ) (hz : |z| ≤ tol m) :
    pass C (us ++ ((a:ℝ)+z)::vs) ↔ xs.sum + a + ys.sum ≤ m+2 := by
  have rel : List.Forall₂ (fun x (y:ℕ) => |x - (y:ℝ)| ≤ tol m)
      (us ++ ((a:ℝ)+z)::vs) (xs ++ a::ys) :=
    List.rel_append hx (.cons (by simpa using hz) hy)
  have len : (us ++ ((a:ℝ)+z)::vs).length = m+1 := by
    rw [rel.length_eq, List.length_append, List.length_cons, ← Nat.add_assoc, hl]
  unfold pass
  rw [List.take_of_length_le len.le, dot_discrete C len rel, List.sum_append, List.sum_cons,
    ← Nat.add_assoc, len]
  simp

/-- A single high label is placed outside coordinate i. Noise at the
changed coordinate may even be chosen separately before and after. -/
theorem coordinate_effect (hm : 2 ≤ m) (i : ℕ) (hi : i ≤ m) :
    ∃ xs ys : List ℕ, xs.length = i ∧ ys.length = m-i ∧
      xs ++ ys = (m+2)::List.replicate (m-1) 0 ∧
      ∀ us vs : List ℝ, closeLabels m us xs → closeLabels m vs ys →
        ∀ z z' : ℝ, |z| ≤ tol m → |z'| ≤ tol m →
          pass C (us ++ z::vs) ∧ ¬pass C (us ++ (1+z')::vs) := by
  let other := (m+2)::List.replicate (m-1) 0
  have len : other.length = m := by simp only [other, List.length_cons, List.length_replicate]; omega
  let xs := other.take i
  let ys := other.drop i
  have lx : xs.length = i := by simp [xs, len, Nat.min_eq_left hi]
  have ly : ys.length = m-i := by simp [ys, len]
  have hl : xs.length + ys.length = m := by omega
  have eq : xs ++ ys = other := List.take_append_drop _ _
  have hs : xs.sum + ys.sum = m+2 := by rw [← List.sum_append, eq]; simp [other]
  refine ⟨xs, ys, lx, ly, eq, ?_⟩
  intro us vs hx hy z z' hz hz'
  have low := at_slot C hx hy hl 0 z hz
  have high := at_slot C hx hy hl 1 z' hz'
  simp only [Nat.cast_zero, Nat.cast_one, zero_add] at low high
  rw [low, high]
  omega

private theorem centers (m : ℕ) (xs : List ℕ) :
    closeLabels m (xs.map (fun n => (n:ℝ))) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (by simpa using (tol_pos m).le) ih

/-- In particular there are actual windows, identical outside i, whose
decisions differ. Both have length i+1+(m-i) = m+1. -/
theorem coordinate_witness (hm : 2 ≤ m) (i : ℕ) (hi : i ≤ m) :
    ∃ us vs : List ℝ, us.length = i ∧ vs.length = m-i ∧
      pass C (us ++ 0::vs) ∧ ¬pass C (us ++ 1::vs) := by
  obtain ⟨xs, ys, lx, ly, _, h⟩ := coordinate_effect C hm i hi
  have hz : |(0:ℝ)| ≤ tol m := by simpa using (tol_pos m).le
  refine ⟨xs.map (fun n => (n:ℝ)), ys.map (fun n => (n:ℝ)), ?_, ?_, ?_⟩
  · simpa using lx
  · simpa using ly
  · simpa using h _ _ (centers m xs) (centers m ys) 0 0 hz hz

#print axioms normalized_weights
#print axioms normalized_pass
#print axioms coordinate_effect
#print axioms coordinate_witness
end EqualSmooth
