import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Variance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian smoothing of the three-point law

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The parameter `v` is the variance. We first identify it with Mathlib's variance
of the identity random variable by differentiating the cumulant generating
function. This gives an explicit error bound for the small-noise coupling.
The mixture law has a strictly positive analytic density whenever `v ≠ 0`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace EqualNoise

private theorem domain (v : ℝ≥0) :
    (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
  have hmap : (gaussianReal 0 v).map id = gaussianReal 0 v := Measure.map_id
  have hu : integrableExpSet id (gaussianReal 0 v) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x : ℝ => Real.exp (t * id x)) (gaussianReal 0 v)
    by_contra h
    have bad := mgf_undef (X := id) (t := t) h
    rw [mgf_gaussianReal hmap] at bad
    exact (Real.exp_pos _).ne' bad
  rw [hu, interior_univ]
  exact Set.mem_univ _

private theorem cgf_deriv (v : ℝ≥0) :
    deriv (cgf id (gaussianReal 0 v)) = fun t => (v : ℝ) * t := by
  have hmap : (gaussianReal 0 v).map id = gaussianReal 0 v := Measure.map_id
  have heq : cgf id (gaussianReal 0 v) = fun t => (v : ℝ) * t ^ 2 / 2 := by
    funext t
    rw [cgf_gaussianReal hmap, zero_mul, zero_add]
  funext t
  rw [heq, (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2).deriv]
  norm_num
  ring

theorem centered (v : ℝ≥0) : (∫ x, id x ∂gaussianReal 0 v) = 0 := by
  have h := deriv_cgf_zero (domain v)
  rw [cgf_deriv] at h
  simpa using h.symm

theorem variance_centered (v : ℝ≥0) : variance id (gaussianReal 0 v) = v := by
  have h := iteratedDeriv_two_cgf_eq_integral (domain v)
  rw [iteratedDeriv_succ, iteratedDeriv_one, cgf_deriv,
    ((hasDerivAt_id' (0 : ℝ)).const_mul (v : ℝ)).deriv, mgf_zero] at h
  rw [variance_eq_integral aemeasurable_id, centered]
  simpa using h.symm

theorem tail (v : ℝ≥0) (t : ℝ) (ht : 0 < t) :
    (gaussianReal 0 v).real {x | t < |x|} ≤ (v : ℝ) / t ^ 2 := by
  have hLp : MemLp id 2 (gaussianReal 0 v) := by
    simpa using memLp_of_mem_interior_integrableExpSet (domain v) 2
  have h := meas_ge_le_variance_div_sq hLp ht
  rw [centered, variance_centered] at h
  simp only [id_eq, sub_zero] at h
  have h' : (gaussianReal 0 v) {x | t < |x|} ≤ ENNReal.ofReal ((v : ℝ) / t ^ 2) :=
    (measure_mono (show {x : ℝ | t < |x|} ⊆ {x | t ≤ |x|} from
      fun x hx => (show t < |x| from hx).le)).trans h
  simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ (v : ℝ) / t ^ 2)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

theorem chart_tail (v : ℝ≥0) (k : ℕ) (hk : 0 < k) :
    (gaussianReal 0 v).real {x | 1 / (4 * (k : ℝ)) < |x|} ≤ 16 * (k : ℝ) ^ 2 * (v : ℝ) := by
  calc
    _ ≤ (v : ℝ) / (1 / (4 * (k : ℝ))) ^ 2 := tail v _ (by positivity)
    _ = _ := by rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; ring

/-- The two small-error requirements in the good-suffix argument can be met
simultaneously with a strictly positive variance, for every positive margin. -/
theorem exists_variance (k R : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : ℝ≥0, 0 < v ∧
      16 * (k : ℝ) ^ 2 * (v : ℝ) ≤ min (1 / (4 * (k : ℝ)))
        (δ / (4 * (1 + (R : ℝ) * 2 ^ (2 * k)))) := by
  let b : ℝ := min (1 / (4 * (k : ℝ))) (δ / (4 * (1 + (R : ℝ) * 2 ^ (2 * k))))
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < 16 * (k : ℝ) ^ 2 := by positivity
  refine ⟨⟨b / (16 * (k : ℝ) ^ 2), (div_pos hb ha).le⟩, div_pos hb ha, ?_⟩
  exact (mul_div_cancel₀ b ha.ne').le

/-- Convolution of the atomic law on `0, 1, H` with centered Gaussian noise. -/
def mixture (H : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (1 / 20) • gaussianReal 0 v +
    ENNReal.ofReal (9 / 20) • gaussianReal 1 v +
    ENNReal.ofReal (10 / 20) • gaussianReal H v

instance mixture_probability (H : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (mixture H v) where
  measure_univ := by
    simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Integration against the smoothed law amounts to mixing the three translations
of a single centered noise variable. The formula also holds at zero variance. -/
theorem mixture_apply (H : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, f x ∂mixture H v) =
      ((∫ x, f (0 + x) ∂gaussianReal 0 v) + 9 * (∫ x, f (1 + x) ∂gaussianReal 0 v) +
        10 * (∫ x, f (H + x) ∂gaussianReal 0 v)) / 20 := by
  have hi (a : ℝ) : Integrable f (gaussianReal a v) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2
  have his (a b : ℝ) : Integrable f (ENNReal.ofReal b • gaussianReal a v) :=
    (hi a).smul_measure ENNReal.ofReal_ne_top
  have shifted (a : ℝ) :
      (∫ x, f x ∂gaussianReal a v) = ∫ x, f (a + x) ∂gaussianReal 0 v := by
    have heq : (gaussianReal 0 v).map (a + ·) = gaussianReal a v := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := v) a
    rw [← heq]
    exact integral_map (show Measurable (fun x : ℝ => a + x) from
      measurable_const.add measurable_id).aemeasurable hf.aestronglyMeasurable
  rw [mixture, integral_add_measure ((his _ _).add_measure (his _ _)) (his _ _),
    integral_add_measure (his _ _) (his _ _)]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 20),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 20),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 20)]
  rw [shifted 0, shifted 1, shifted H]
  ring

def density (H : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  1 / 20 * gaussianPDFReal 0 v x + 9 / 20 * gaussianPDFReal 1 v x +
    10 / 20 * gaussianPDFReal H v x

theorem density_pos (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) : 0 < density H v x := by
  have h0 := gaussianPDFReal_pos 0 v x hv
  have h1 := gaussianPDFReal_pos 1 v x hv
  have hH := gaussianPDFReal_pos H v x hv
  unfold density
  positivity

private theorem component_analytic (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    AnalyticAt ℝ (gaussianPDFReal a v) x := by
  rw [gaussianPDFReal_def]
  simp only [div_eq_mul_inv]
  fun_prop

theorem density_analytic (H : ℝ) (v : ℝ≥0) (x : ℝ) : AnalyticAt ℝ (density H v) x := by
  exact ((analyticAt_const.mul (component_analytic 0 v x)).add
    (analyticAt_const.mul (component_analytic 1 v x))).add
      (analyticAt_const.mul (component_analytic H v x))

theorem mixture_eq (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    mixture H v = volume.withDensity (fun x => ENNReal.ofReal (density H v x)) := by
  have heq : (fun x => ENNReal.ofReal (density H v x)) =
      ENNReal.ofReal (1 / 20) • gaussianPDF 0 v +
        ENNReal.ofReal (9 / 20) • gaussianPDF 1 v +
        ENNReal.ofReal (10 / 20) • gaussianPDF H v := by
    funext x
    have h0 := gaussianPDFReal_nonneg 0 v x
    have h1 := gaussianPDFReal_nonneg 1 v x
    have hH := gaussianPDFReal_nonneg H v x
    simp only [density, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  have hmeas (a b : ℝ) : Measurable (ENNReal.ofReal b • gaussianPDF a v) := by
    change Measurable (fun x => ENNReal.ofReal b * gaussianPDF a v x)
    exact measurable_const.mul (measurable_gaussianPDF a v)
  rw [heq, withDensity_add_right _ (hmeas H _),
    withDensity_add_right _ (hmeas 1 _),
    withDensity_smul _ (measurable_gaussianPDF 0 v),
    withDensity_smul _ (measurable_gaussianPDF 1 v),
    withDensity_smul _ (measurable_gaussianPDF H v)]
  simp only [mixture, gaussianReal_of_var_ne_zero _ hv]

/-- Every set of positive Lebesgue measure has positive mixture mass. -/
theorem volume_ac (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : volume ≪ mixture H v := by
  rw [mixture_eq H v hv]
  have h : Continuous (density H v) := continuous_iff_continuousAt.mpr
    (fun x => (density_analytic H v x).continuousAt)
  exact withDensity_absolutelyContinuous' h.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (density_pos H v hv x)).ne')

theorem neighborhood_pos (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a r : ℝ) (hr : 0 < r) :
    0 < (mixture H v).real {x | |x-a| ≤ r} := by
  have hset : {x | |x-a| ≤ r} = Metric.closedBall a r := by
    ext x
    simp [Metric.mem_closedBall, Real.dist_eq]
  rw [hset]
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
  intro hz
  have h0 := volume_ac H v hv ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)
  rw [Real.volume_closedBall] at h0
  exact (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < 2*r)).ne' h0

end EqualNoise
