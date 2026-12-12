import GaussianChart
import Pivotal
import Uniform
import Alarm

/-! # The equal-weight boundary, stated for product probabilities

Read `boundary` first. A chart of span m+1 uses m old readings and one
fresh reading. All probabilities below are finite product measures. The
waiting time counts complete windows, including the first failure.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/
noncomputable section
open MeasureTheory EqualNoise EqualProduct EqualRealPairs
open scoped NNReal
namespace EqualSmooth

def pairP (μ : Measure ℝ) (c : ℝ) (n : ℕ) :=
  (Measure.pi (fun _ : Fin (n+1) => μ)).real {x | PassPairs c n x}

def windowP {m : ℕ} (C : Chart m) (μ : Measure ℝ) (n : ℕ) :=
  (Measure.pi (fun _ : Fin (m+n) => μ)).real {x | Survives C (m+n) [] x}

theorem windowP_eq {m : ℕ} (C : Chart m) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    windowP C μ = survival C (realLaw μ) :=
  funext fun n => (survival_eq C μ (m+n)).symm

theorem first_alarm {m : ℕ} (C : Chart m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    firstMass (windowP C μ) n =
      (Measure.pi (fun _ : Fin (m+n+1) => μ)).real {x |
        Survives C (m+n) [] (earlier x) ∧
        (m:ℝ)+2+1/2 < dot C.w ((List.ofFn x).reverse.take (m+1))} := by
  rw [windowP_eq, alarm_eq]
  simp only [alarm_iff]

theorem uniform_reversals (m : ℕ) (hm : 2 ≤ m) (C : Chart m) :
    Reverses m (windowP C (EqualBounded.perturb m (EqualBounded.uniform m))) := by
  rw [windowP_eq]
  apply real_reversals C (EqualBounded.uniform_control m) hm
  rw [eta, mul_zero]
  exact div_nonneg (delta_pos m hm).le (by norm_num)

theorem two_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (hp : 0 < pairP μ c 1) (hl : pairP μ c 1 < 1) :
    (∀ n, 0 < pairP μ c n) ∧ pairP μ c 2 < pairP μ c 1 ∧
    (∀ n ≥ 1, pairP μ c (n+1) / pairP μ c n ≤ pairP μ c 2 / pairP μ c 1) ∧
    (∑' n, firstMass (pairP μ c) n) = 1 ∧
    Summable (fun n : ℕ => ((n:ℝ)+1) * firstMass (pairP μ c) n) ∧
    moment (pairP μ c) ≤ proposed (pairP μ c) 1 := by
  have he : pairP μ c = p μ c := funext fun n => (p_eq_product μ c n).symm
  rw [he] at hp hl ⊢
  obtain ⟨hm, hs, hb⟩ := alarm_ceiling μ c hp hl
  refine ⟨p_pos μ c hp, gap_pos μ c hp hl, ratio_ceiling μ c hp, hm, hs, ?_⟩
  simpa only [proposed, Finset.sum_range_one, p_zero, moment, firstMass] using hb

/-- The two ceilings at span two and strict reversals of both at every
larger span. Each variance is chosen before the weights are specified. -/
theorem boundary :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ),
      0 < pairP μ c 1 → pairP μ c 1 < 1 →
      (∀ n ≥ 1, pairP μ c (n+1) / pairP μ c n ≤ pairP μ c 2 / pairP μ c 1) ∧
      moment (pairP μ c) ≤ proposed (pairP μ c) 1) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ s : ℝ≥0, 0 < s ∧ budget m s ∧
      input m s = volume.withDensity (fun x => ENNReal.ofReal (density ((m:ℝ)+2) s x)) ∧
      (∀ x, 0 < density ((m:ℝ)+2) s x ∧ AnalyticAt ℝ (density ((m:ℝ)+2) s) x) ∧
      ∀ C : Chart m, Reverses m (windowP C (input m s))) := by
  constructor
  · intro μ _ c hp hl
    obtain ⟨_, _, hr, _, _, hb⟩ := two_ceiling μ c hp hl
    exact ⟨hr, hb⟩
  · intro m hm
    obtain ⟨s, hs, hb, hd, ha, hr⟩ := analytic_counterexamples m hm
    exact ⟨s, hs, hb, hd, ha, fun C => by rw [windowP_eq]; exact hr C⟩

#print axioms first_alarm
#print axioms uniform_reversals
#print axioms two_ceiling
#print axioms boundary
end EqualSmooth
