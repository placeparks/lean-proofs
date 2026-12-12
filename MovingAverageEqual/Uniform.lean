import Good
import NoiseLaw

/-!
# Bounded noise preserves the entire discrete waiting-time law

The noise may have any probability law supported in the tolerance interval.
The example on page 2 uses normalized Lebesgue measure on its positive half.

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

open MeasureTheory EqualNoise EqualSmooth
open scoped ENNReal

noncomputable section
namespace EqualBounded

/-- Uniform additive noise on the closed interval from zero to `1/(4*(m+1))`. -/
def uniform (m : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (tol m))⁻¹ • volume.restrict (Set.Icc (0:ℝ) (tol m))

instance uniform_probability (m : ℕ) : IsProbabilityMeasure (uniform m) where
  measure_univ := by
    rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tol_pos m)).ne'
      ENNReal.ofReal_ne_top

instance uniform_noAtoms (m : ℕ) : NoAtoms (uniform m) where
  measure_singleton x := by simp [uniform, Measure.smul_apply]

theorem uniform_support (m : ℕ) : ∀ᵐ z ∂uniform m, |z| ≤ tol m := by
  unfold uniform
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [abs_of_nonneg hz.1]
  exact hz.2

private def shift (ν : Measure ℝ) (a : ℝ) := ν.map (a + ·)

private theorem shift_meas (a : ℝ) : Measurable (fun z : ℝ => a+z) :=
  measurable_const.add measurable_id

private instance shift_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) :
    IsProbabilityMeasure (shift ν a) :=
  isProbabilityMeasure_map (shift_meas a).aemeasurable

private instance shift_noAtoms (ν : Measure ℝ) [NoAtoms ν] (a : ℝ) :
    NoAtoms (shift ν a) where
  measure_singleton x := by
    rw [shift, Measure.map_apply (shift_meas _) (measurableSet_singleton _)]
    apply Set.Subsingleton.measure_zero
    intro b hb c hc
    exact add_left_cancel ((show a+b = x from hb).trans (show a+c = x from hc).symm)

/-- Three translates of the same independent noise, with masses 1, 9 and 10
in units of 1/20. For zero noise this recovers the discrete law. -/
def perturb (m : ℕ) (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/20) • shift ν 0 + ENNReal.ofReal (9/20) • shift ν 1 +
    ENNReal.ofReal (10/20) • shift ν ((m:ℝ)+2)

instance perturb_probability (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (perturb m ν) where
  measure_univ := by
    simp only [perturb, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

instance perturb_noAtoms (m : ℕ) (ν : Measure ℝ) [NoAtoms ν] :
    NoAtoms (perturb m ν) where
  measure_singleton x := by simp [perturb, Measure.add_apply, Measure.smul_apply]

variable (m : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hν : ∀ᵐ z ∂ν, |z| ≤ tol m) {f g : ℝ → ℝ}

private def part (ν : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) := ∫ z, f (a+z) ∂ν

private theorem avg (hf : Test f) :
    (realLaw (perturb m ν)).avg f =
      (part ν f 0 + 9 * part ν f 1 + 10 * part ν f ((m:ℝ)+2)) / 20 := by
  have his (a b : ℝ) : Integrable f (ENNReal.ofReal b • shift ν a) :=
    (testInt _ hf).smul_measure ENNReal.ofReal_ne_top
  have he (a : ℝ) : (∫ z, f z ∂shift ν a) = part ν f a :=
    integral_map (shift_meas a).aemeasurable hf.anti.measurable.aestronglyMeasurable
  change (∫ z, f z ∂perturb m ν) = _
  rw [perturb, integral_add_measure ((his _ _).add_measure (his _ _)) (his _ _),
    integral_add_measure (his _ _) (his _ _)]
  simp only [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/20),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 9/20),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10/20), he]
  ring

include hν

private theorem fixed (a b : ℝ) (h : ∀ z, |z| ≤ tol m → f (a+z) = b) :
    part ν f a = b := by
  have eq : (fun z => f (a+z)) =ᵐ[ν] fun _ => b := hν.mono h
  rw [part, integral_congr_ae eq, integral_const, measureReal_univ_eq_one, one_smul]

private theorem low_mass :
    (1:ℝ)/2 ≤ (realLaw (perturb m ν)).avg (lowInd (1+tol m)) := by
  rw [avg _ _ (low_test _)]
  have one (a : ℝ) (ha : a ≤ 1) : part ν (lowInd (1+tol m)) a = 1 := by
    apply fixed m ν hν
    exact fun _ hz => if_pos (add_le_add ha (abs_le.mp hz).2)
  have hp : 0 ≤ part ν (lowInd (1+tol m)) ((m:ℝ)+2) :=
    integral_nonneg (fun _ => ((low_test _).bound _).1)
  rw [one 0 zero_le_one, one 1 le_rfl]
  linarith

private theorem compare (hf : Test f) (hg : Test g) {c : ℝ}
    (h : ∀ (a : ℕ) (z : ℝ), a=0 ∨ a=1 ∨ a=m+2 → |z| ≤ tol m →
      c*g ((a:ℝ)+z) ≤ f ((a:ℝ)+z)) :
    c * (realLaw (perturb m ν)).avg g ≤ (realLaw (perturb m ν)).avg f := by
  have hi {u : ℝ → ℝ} (hu : Test u) (a : ℝ) : Integrable (fun z => u (a+z)) ν :=
    testInt ν ⟨fun _ => hu.bound _, fun _ _ hy => hu.anti (add_le_add_left hy _)⟩
  have line (a : ℕ) (ha : a=0 ∨ a=1 ∨ a=m+2) :
      c * part ν g (a:ℝ) ≤ part ν f (a:ℝ) := by
    unfold part
    rw [← integral_const_mul]
    exact integral_mono_ae ((hi hg _).const_mul _) (hi hf _) (hν.mono fun z hz => h a z ha hz)
  have h0 := line 0 (.inl rfl)
  have h1 := line 1 (.inr (.inl rfl))
  have h2 := line (m+2) (.inr (.inr rfl))
  push_cast at h0 h1 h2
  rw [avg _ _ hg, avg _ _ hf]
  linarith only [h0, h1, h2]

/-- Bounded noise has no bad draws. Hence its good law is the full law. -/
theorem control : Control m (realLaw (perturb m ν)) (realLaw (perturb m ν)) 0 (1/2) where
  prob := by simp [realLaw]
  ep := le_rfl
  el := zero_lt_one
  pl := by norm_num
  pu := by norm_num
  pow := by simpa using pow_bound m (tol_pos m).le zero_lt_one le_rfl
  low := low_avg _ _ _ (by norm_num) (by norm_num) (low_mass m ν hν)
  sub := fun _ => le_rfl
  err := by intros; simp
  exactGood := by
    intro f hf a b d ha hb hd
    rw [avg _ _ hf, fixed m ν hν 0 a ha, fixed m ν hν 1 b hb, fixed m ν hν _ d hd]
    ring
  goodLower := fun {_ _} hf hg {_} _ => compare m ν hν hf hg
  add := fun {_ _ _} hf hg hu {_} _ => add_avg _ hf hg hu

theorem count (C : Chart m) (hm : 2 ≤ m) (n : ℕ) :
    prob C (realLaw (perturb m ν)) n = (1/20:ℝ)^n * (EqualProcess.follow m n []:ℝ) := by
  simpa only [prob, sub_zero] using
    run_count C (control m ν hν) hm n [] [] (by simp [Near])

/-- This is equality as functions of the horizon, also for the initial
incomplete windows. Taking differences or summing tails preserves it. -/
theorem same_as_discrete (C : Chart m) (hm : 2 ≤ m) :
    prob C (realLaw (perturb m ν)) = prob C (realLaw (perturb m (Measure.dirac 0))) := by
  have hd : ∀ᵐ z ∂Measure.dirac (0:ℝ), |z| ≤ tol m := by
    simpa using (tol_pos m).le
  funext n
  rw [count m ν hν C hm, count m _ hd C hm]

omit hν in
theorem uniform_control (m : ℕ) :
    Control m (realLaw (perturb m (uniform m))) (realLaw (perturb m (uniform m))) 0 (1/2) :=
  control m (uniform m) (uniform_support m)

omit hν in
theorem uniform_count {m : ℕ} (C : Chart m) (hm : 2 ≤ m) (n : ℕ) :
    prob C (realLaw (perturb m (uniform m))) n =
      (1/20:ℝ)^n * (EqualProcess.follow m n []:ℝ) :=
  count m (uniform m) (uniform_support m) C hm n

#print axioms uniform_control
#print axioms uniform_count
#print axioms same_as_discrete
#print axioms perturb_noAtoms

end EqualBounded
