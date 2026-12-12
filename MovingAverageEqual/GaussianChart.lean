import RealMean
import NoiseLaw

/-! # A single positive analytic density for all weights at a fixed span

The parameter m counts the earlier readings in the current window, so the
span is m+1. The distribution may vary with m. The variance condition is
uniform over the entire box of weights and all conditioning indices.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

open MeasureTheory EqualNoise
open scoped NNReal
noncomputable section
namespace EqualSmooth

def equalChart (m : ℕ) : Chart m where
  w := fun _ => 1
  band := fun _ => by rw [sub_self, abs_zero]; positivity

/-- The parameter is variance, i.e. σ² in the paper. -/
def budget (m : ℕ) (s : ℝ≥0) : Prop :=
  16 * ((m:ℝ)+1)^2 * (s:ℝ) ≤ min (tol m)
    (delta m / (4 * (1 + (4*(m:ℝ)+1) * amp m)))

def input (m : ℕ) (s : ℝ≥0) := mixture ((m:ℝ)+2) s

instance input_probability (m : ℕ) (s : ℝ≥0) : IsProbabilityMeasure (input m s) :=
  mixture_probability _ _

theorem budget_exists (m : ℕ) (hm : 2 ≤ m) : ∃ s : ℝ≥0, 0 < s ∧ budget m s := by
  obtain ⟨s, hs, hb⟩ := exists_variance (m+1) (4*m+1) (by omega) _ (delta_pos m hm)
  push_cast at hb
  exact ⟨s, hs, hb⟩

theorem gaussian_reversals (m : ℕ) (hm : 2 ≤ m) (s : ℝ≥0) (hs : budget m s)
    (C : Chart m) : Reverses m (survival C (realLaw (input m s))) := by
  have h := (bad_le m s).trans hs
  have ht := h.trans (min_le_left _ _)
  have he := h.trans (min_le_right _ _)
  unfold amp at he
  rw [le_div_iff₀ (by positivity)] at he
  apply real_reversals C (control m s ht) hm
  unfold eta amp
  linarith only [he]

/-- Both counterexamples with one input law. The existential quantifier on
variance comes before the universal quantifier on the chart. -/
theorem analytic_counterexamples (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : ℝ≥0, 0 < s ∧ budget m s ∧
      input m s = volume.withDensity (fun x => ENNReal.ofReal (density ((m:ℝ)+2) s x)) ∧
      (∀ x, 0 < density ((m:ℝ)+2) s x ∧ AnalyticAt ℝ (density ((m:ℝ)+2) s) x) ∧
      ∀ C : Chart m, Reverses m (survival C (realLaw (input m s))) := by
  obtain ⟨s, hs, hb⟩ := budget_exists m hm
  exact ⟨s, hs, hb, mixture_eq _ _ hs.ne',
    fun x => ⟨density_pos _ _ hs.ne' x, density_analytic _ _ x⟩,
    gaussian_reversals m hm s hb⟩

theorem equal_weight_gaussian (k : ℕ) (hk : 3 ≤ k) :
    ∃ s : ℝ≥0, 0 < s ∧ budget (k-1) s ∧
      Reverses (k-1) (survival (equalChart (k-1)) (realLaw (input (k-1) s))) := by
  obtain ⟨s, hs, hb, _, _, all⟩ := analytic_counterexamples (k-1) (by omega)
  exact ⟨s, hs, hb, all _⟩

#print axioms budget_exists
#print axioms gaussian_reversals
#print axioms analytic_counterexamples
#print axioms equal_weight_gaussian
end EqualSmooth
