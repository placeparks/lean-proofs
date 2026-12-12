import Coordinates
import Noise
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.List.OfFn

/-! # Positive probability of a change on resampling any coordinate

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Use m+2 independent real readings. Two adjacent readings supply the old
and fresh values at coordinate i of a window of length m+1. The remaining
m readings are held fixed in the two tests. A single measurable rectangle
of positive probability works simultaneously for all allowed weights.
-/

open MeasureTheory EqualNoise
open scoped NNReal
noncomputable section
namespace EqualSmooth

def rectangle (m : ℕ) (ys : List ℕ) : Set (Fin ys.length → ℝ) :=
  Set.pi Set.univ (fun i : Fin ys.length => {x | |x - (ys.get i:ℝ)| ≤ tol m})

private theorem in_rectangle (m : ℕ) (ys : List ℕ) (r : Fin ys.length → ℝ)
    (hr : r ∈ rectangle m ys) : closeLabels m (List.ofFn r) ys := by
  induction ys with
  | nil => simp [closeLabels]
  | cons a ys ih =>
    rw [List.ofFn_succ]
    refine List.Forall₂.cons (hr (0 : Fin (ys.length+1)) trivial) (ih (fun i => r i.succ) ?_)
    exact fun i _ => hr i.succ trivial

theorem rectangle_pos (m : ℕ) (ys : List ℕ) (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    0 < (Measure.pi (fun _ : Fin ys.length => mixture H v)).real (rectangle m ys) := by
  rw [measureReal_def, rectangle, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_pos (fun i _ => neighborhood_pos H v hv _ _ (tol_pos m))

private theorem pivotal_core (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ≤ m)
    (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ s : Set (Fin (m+2) → ℝ), MeasurableSet s ∧
      0 < (Measure.pi (fun _ : Fin (m+2) => mixture H v)).real s ∧
      ∀ r ∈ s, ∃ (us vs : List ℝ) (a b : ℝ), us.length = i ∧ vs.length = m-i ∧
        List.ofFn r = us ++ a::b::vs ∧
        ∀ C : Chart m, pass C (us ++ a::vs) ∧ ¬pass C (us ++ b::vs) := by
  let rest := (m+2)::List.replicate (m-1) 0
  let xs := rest.take i
  let ys := rest.drop i
  have lr : rest.length = m := by
    simp only [rest, List.length_cons, List.length_replicate]; omega
  have lx : xs.length = i := by simp [xs, lr, Nat.min_eq_left hi]
  have ly : ys.length = m-i := by simp [ys, lr]
  let labels := xs ++ 0::1::ys
  have len : labels.length = m+2 := by
    simp only [labels, List.length_append, List.length_cons]; omega
  rw [← len]
  refine ⟨rectangle m labels, ?_, rectangle_pos m labels H v hv, ?_⟩
  · apply MeasurableSet.univ_pi
    exact fun _ => measurableSet_le (measurable_id.sub measurable_const).abs measurable_const
  intro r hr
  have near := in_rectangle m labels r hr
  have hu := List.forall₂_take_append (List.ofFn r) xs (0::1::ys) near
  have hrest := List.forall₂_drop_append (List.ofFn r) xs (0::1::ys) near
  obtain ⟨a, t, ha, htail, ea⟩ := List.forall₂_cons_right_iff.mp hrest
  obtain ⟨b, vs, hb, hv', eb⟩ := List.forall₂_cons_right_iff.mp htail
  refine ⟨_, vs, a, b, hu.length_eq.trans lx, hv'.length_eq.trans ly, ?_, ?_⟩
  · rw [← eb, ← ea, List.take_append_drop]
  intro C
  obtain ⟨xs', ys', hx', _, he, effect⟩ := coordinate_effect C hm i hi
  change xs' ++ ys' = rest at he
  have ex : xs' = xs := by rw [show xs = rest.take i by rfl, ← he, ← hx', List.take_left]
  have ey : ys' = ys := by rw [show ys = rest.drop i by rfl, ← he, ← hx', List.drop_left]
  rw [ex, ey] at effect
  have a0 : |a| ≤ tol m := by simpa using ha
  have b1 : |b - 1| ≤ tol m := by simpa using hb
  simpa using effect _ _ hu hv' a (b-1) a0 b1

/-- For the positive-variance mixture, every coordinate is pivotal with
positive probability. No choice of noise level depending on i is needed. -/
theorem pivotal (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ≤ m)
    (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ s : Set (Fin (m+2) → ℝ), MeasurableSet s ∧
      0 < (Measure.pi (fun _ : Fin (m+2) => mixture ((m:ℝ)+2) v)).real s ∧
      ∀ r ∈ s, ∃ (us vs : List ℝ) (a b : ℝ), us.length = i ∧ vs.length = m-i ∧
        List.ofFn r = us ++ a::b::vs ∧
        ∀ C : Chart m, pass C (us ++ a::vs) ∧ ¬pass C (us ++ b::vs) :=
  pivotal_core m hm i hi _ v hv

#print axioms rectangle_pos
#print axioms pivotal
end EqualSmooth
