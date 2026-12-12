import Evolution
import Noise

/-!
# The Gaussian law and its restriction to good noise

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

At a single step we integrate a bounded decreasing test function of a real
reading. The good law omits draws where the additive noise is too large,
without renormalizing. Both operations are precise Lebesgue integrals.
-/

open MeasureTheory ProbabilityTheory EqualSmooth
open scoped NNReal

noncomputable section
namespace EqualNoise

variable {m : ℕ} {v : ℝ≥0} {f g : ℝ → ℝ}

theorem testInt (μ : Measure ℝ) [IsFiniteMeasure μ] (h : Test f) :
    Integrable f μ := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) h.anti.measurable.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h.bound x).1]; exact (h.bound x).2

private theorem int_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    (hf : Test f) : (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (hf.bound x).1), ?_⟩
  have hu := integral_mono (testInt μ hf) (integrable_const (1 : ℝ)) (fun x => (hf.bound x).2)
  rw [integral_const, smul_eq_mul, mul_one] at hu
  exact hu.trans hμ

private theorem int_compare (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1)
    (hf : Test f) (hg : Test g) {c d : ℝ} (hd : 0 ≤ d) (h : ∀ x, f x ≤ c * g x + d) :
    (∫ x, f x ∂μ) ≤ c * (∫ x, g x ∂μ) + d := by
  have hu := integral_mono (testInt μ hf)
    (((testInt μ hg).const_mul c).add (integrable_const d)) h
  simp only [Pi.add_apply] at hu
  rw [integral_add ((testInt μ hg).const_mul c) (integrable_const d), integral_const_mul,
    integral_const, smul_eq_mul] at hu
  exact hu.trans (add_le_add_left (mul_le_of_le_one_left hd hμ) _)

def realLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : Law where
  avg f := ∫ x, f x ∂μ
  bound := int_bound μ measureReal_le_one
  compare {_ _} hf hg {_ _} _ hd h := int_compare μ measureReal_le_one hf hg hd h

def bad (m : ℕ) (v : ℝ≥0) : ℝ := (gaussianReal 0 v).real {x | tol m < |x|}

theorem bad_le (m : ℕ) (v : ℝ≥0) : bad m v ≤ 16 * ((m : ℝ) + 1)^2 * (v : ℝ) := by
  simpa only [bad, tol, Nat.cast_add, Nat.cast_one] using chart_tail v (m+1) (by omega)

private def goodSet (m : ℕ) : Set ℝ := {z | |z| ≤ tol m}

private theorem good_meas (m : ℕ) : MeasurableSet (goodSet m) :=
  measurableSet_le measurable_id.abs measurable_const

private theorem good_compl (m : ℕ) : (goodSet m)ᶜ = {z | tol m < |z|} := by
  ext z
  simp [goodSet]

private theorem good_mass (m : ℕ) (v : ℝ≥0) :
    (gaussianReal 0 v).real (goodSet m) = 1 - bad m v := by
  unfold bad
  rw [← good_compl, measureReal_compl (good_meas _), measureReal_univ_eq_one]
  ring

private def trio (m : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  (f (0+z) + 9*f (1+z) + 10*f (((m:ℝ)+2)+z)) / 20

private theorem trio_test (m : ℕ) (hf : Test f) : Test (trio m f) := by
  constructor
  · intro x
    have h0 := hf.bound (0+x)
    have h1 := hf.bound (1+x)
    have h2 := hf.bound (((m:ℝ)+2)+x)
    unfold trio
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · intro x y hxy
    unfold trio
    linarith only [hf.anti (add_le_add_left hxy (0:ℝ)), hf.anti (add_le_add_left hxy (1:ℝ)),
      hf.anti (add_le_add_left hxy ((m:ℝ)+2))]

private theorem full_avg (m : ℕ) (v : ℝ≥0) (hf : Test f) :
    (realLaw (mixture ((m:ℝ)+2) v)).avg f = ∫ z, trio m f z ∂gaussianReal 0 v := by
  have h (a : ℝ) : Integrable (fun z => f (a+z)) (gaussianReal 0 v) :=
    testInt _ ⟨fun _ => hf.bound _, fun _ _ hxy => hf.anti (add_le_add_left hxy _)⟩
  have h01 : Integrable (fun z => f (0+z) + 9*f (1+z)) (gaussianReal 0 v) :=
    (h 0).add ((h 1).const_mul 9)
  change (∫ x, f x ∂mixture ((m:ℝ)+2) v) = _
  rw [mixture_apply _ _ f hf.anti.measurable hf.bound]
  unfold trio
  rw [integral_div, integral_add h01 ((h _).const_mul 10),
    integral_add (h 0) ((h 1).const_mul 9), integral_const_mul, integral_const_mul]

private theorem good_le (m : ℕ) (v : ℝ≥0) :
    ((gaussianReal 0 v).restrict (goodSet m)).real Set.univ ≤ 1 := by
  simpa [Measure.real] using
    (measureReal_le_one (μ := gaussianReal 0 v) (s := goodSet m))

def goodLaw (m : ℕ) (v : ℝ≥0) : Law where
  avg f := ∫ z in goodSet m, trio m f z ∂gaussianReal 0 v
  bound hf := int_bound _ (good_le m v) (trio_test m hf)
  compare {_ _} hf hg {_ _} _ hd h := by
    apply int_compare _ (good_le m v) (trio_test m hf) (trio_test m hg) hd
    intro x
    unfold trio
    linarith only [h (0+x), h (1+x), h (((m:ℝ)+2)+x)]

private theorem split_avg (m : ℕ) (v : ℝ≥0) (hf : Test f) :
    (realLaw (mixture ((m:ℝ)+2) v)).avg f = (goodLaw m v).avg f +
      ∫ z in (goodSet m)ᶜ, trio m f z ∂gaussianReal 0 v := by
  rw [full_avg m v hf]
  exact (integral_add_compl (good_meas m) (testInt _ (trio_test m hf))).symm

private theorem sub_avg (m : ℕ) (v : ℝ≥0) (hf : Test f) :
    (goodLaw m v).avg f ≤ (realLaw (mixture ((m:ℝ)+2) v)).avg f := by
  rw [split_avg m v hf]
  exact le_add_of_nonneg_right (integral_nonneg fun x => ((trio_test m hf).bound x).1)

private theorem err_avg (m : ℕ) (v : ℝ≥0) (hf : Test f) {b : ℝ} (hb : ∀ x, f x ≤ b) :
    (realLaw (mixture ((m:ℝ)+2) v)).avg f ≤ (goodLaw m v).avg f + bad m v * b := by
  rw [split_avg m v hf]
  apply add_le_add_left
  have h : ∀ x, trio m f x ≤ b := by
    intro x
    unfold trio
    linarith only [hb (0+x), hb (1+x), hb (((m:ℝ)+2)+x)]
  have hu := integral_mono (testInt ((gaussianReal 0 v).restrict (goodSet m)ᶜ)
    (trio_test m hf)) (integrable_const b) h
  rw [setIntegral_const, smul_eq_mul, good_compl] at hu
  rw [good_compl]
  exact hu

private theorem exact_avg (m : ℕ) (v : ℝ≥0) (a b d : ℝ)
    (ha : ∀ z : ℝ, |z| ≤ tol m → f ((0:ℝ)+z) = a)
    (hb : ∀ z : ℝ, |z| ≤ tol m → f (1+z) = b)
    (hd : ∀ z : ℝ, |z| ≤ tol m → f (((m:ℝ)+2)+z) = d) :
    (goodLaw m v).avg f = ((1-bad m v)/20)*(a+9*b+10*d) := by
  have heq : Set.EqOn (trio m f) (fun _ => (a+9*b+10*d)/20) (goodSet m) := by
    intro z hz
    rw [trio, ha z hz, hb z hz, hd z hz]
  change (∫ z in goodSet m, trio m f z ∂gaussianReal 0 v) = _
  rw [setIntegral_congr_fun (good_meas m) heq, setIntegral_const, smul_eq_mul, good_mass]
  ring

private theorem lower_avg (m : ℕ) (v : ℝ≥0) (hf : Test f) (hg : Test g) {c : ℝ}
    (h : ∀ (a : ℕ) (z : ℝ), a=0 ∨ a=1 ∨ a=m+2 → |z| ≤ tol m →
      c*g ((a:ℝ)+z) ≤ f ((a:ℝ)+z)) :
    c * (goodLaw m v).avg g ≤ (goodLaw m v).avg f := by
  change c * (∫ z in goodSet m, trio m g z ∂gaussianReal 0 v) ≤
    ∫ z in goodSet m, trio m f z ∂gaussianReal 0 v
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((testInt _ (trio_test m hg)).const_mul c).integrableOn
    (testInt _ (trio_test m hf)).integrableOn (good_meas m)
  intro z hz
  have h0 := h 0 z (.inl rfl) hz
  have h1 := h 1 z (.inr (.inl rfl)) hz
  have h2 := h (m+2) z (.inr (.inr rfl)) hz
  push_cast at h0 h1 h2
  unfold trio
  linarith only [h0, h1, h2]

theorem add_avg (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (hf : Test f) (hg : Test g) (hu : Test u) {c : ℝ} (h : ∀ x, f x ≤ g x + c * u x) :
    (realLaw μ).avg f ≤ (realLaw μ).avg g + c * (realLaw μ).avg u := by
  have hle := integral_mono (testInt μ hf) ((testInt μ hg).add ((testInt μ hu).const_mul c)) h
  simp only [Pi.add_apply] at hle
  rw [integral_add (testInt μ hg) ((testInt μ hu).const_mul c), integral_const_mul] at hle
  exact hle

def lowInd (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem low_test (t : ℝ) : Test (lowInd t) := by
  constructor
  · intro x
    unfold lowInd
    split <;> simp
  · intro x y hxy
    unfold lowInd
    split
    next h => rw [if_pos (hxy.trans h)]
    · split <;> simp

private theorem low_mass (m : ℕ) (v : ℝ≥0) :
    (1-bad m v)/2 ≤ (realLaw (mixture ((m:ℝ)+2) v)).avg (lowInd (1+tol m)) := by
  apply le_trans _ (sub_avg m v (low_test _))
  have h : ∀ z ∈ goodSet m, (1:ℝ) / 2 ≤ trio m (lowInd (1+tol m)) z := by
    intro z hz
    have hu := (abs_le.mp (show |z| ≤ tol m from hz)).2
    unfold trio
    rw [show lowInd (1+tol m) (0+z) = 1 from if_pos (by linarith),
      show lowInd (1+tol m) (1+z) = 1 from if_pos (by linarith)]
    linarith only [((low_test (1+tol m)).bound (((m:ℝ)+2)+z)).1]
  have hle := setIntegral_mono_on (integrable_const (1/2 : ℝ)).integrableOn
    (testInt (gaussianReal 0 v) (trio_test m (low_test (1+tol m)))).integrableOn
    (good_meas m) h
  rw [setIntegral_const, smul_eq_mul, good_mass, ← mul_div_assoc, mul_one] at hle
  exact hle

/-- On the low interval, both the test and its mass are biased upwards by
decreasing weights. The pointwise inequality below uses only a lower bound
on this interval's mass. -/
theorem low_avg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : p ≤ (realLaw μ).avg (lowInd t))
    (hf : Test f) (hg : Test g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, x ≤ t → c*g x ≤ f x) :
    p*c*(realLaw μ).avg g ≤ (realLaw μ).avg f := by
  have pt (x : ℝ) : p*c*g x + c*g t * lowInd t x ≤ f x + p*(c*g t) := by
    unfold lowInd
    split
    next hx =>
      have h' := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') hc)
        (sub_nonneg.mpr (hg.anti hx))
      linarith only [h', h x hx]
    next hx =>
      have h' := mul_le_mul_of_nonneg_left (hg.anti (le_of_not_ge hx)) (mul_nonneg hp hc)
      linarith only [h', (hf.bound x).1]
  have hi := (testInt μ hg).const_mul (p*c)
  have hj := (testInt μ (low_test t)).const_mul (c*g t)
  have hu := integral_mono (hi.add hj) ((testInt μ hf).add (integrable_const (p*(c*g t)))) pt
  simp only [Pi.add_apply] at hu
  rw [integral_add hi hj, integral_add (testInt μ hf) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul] at hu
  have hmass := mul_le_mul_of_nonneg_left hl (mul_nonneg hc (hg.bound t).1)
  change p*c*(∫ x, g x ∂μ) ≤ ∫ x, f x ∂μ
  change c*g t*p ≤ c*g t*(∫ x, lowInd t x ∂μ) at hmass
  linarith only [hu, hmass]

theorem pow_bound (m : ℕ) {e : ℝ} (he : e ≤ tol m) (he' : e < 1) (he0 : 0 ≤ e) :
    (1:ℝ) ≤ 2^(2*(m+1))*((1-e)/2)^(2*m+1) := by
  have h := one_add_mul_le_pow (show -2 ≤ -e by linarith) (2*m+1)
  rw [← sub_eq_add_neg] at h
  push_cast at h
  unfold tol at he
  rw [le_div_iff₀ (by positivity)] at he
  have h' : 1 ≤ 2 * (1-e)^(2*m+1) := by linarith only [h, he, he0]
  rw [show 2*(m+1) = (2*m+1)+1 by omega, pow_succ, div_pow,
    mul_comm (2^(2*m+1) : ℝ) 2, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact h'

/-- This single choice of law and good sublaw works for every chart with
the specified span, including any admissible weights. -/
theorem control (m : ℕ) (v : ℝ≥0) (he : bad m v ≤ tol m) :
    Control m (realLaw (mixture ((m:ℝ)+2) v)) (goodLaw m v) (bad m v) ((1-bad m v)/2) := by
  have hep : 0 ≤ bad m v := ENNReal.toReal_nonneg
  have hel : bad m v < 1 := by
    apply he.trans_lt
    unfold tol
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpl : 0 < (1-bad m v)/2 := by linarith
  have hpu : (1-bad m v)/2 ≤ 1 := by linarith
  exact {
    prob := by simp [realLaw]
    ep := hep
    el := hel
    pl := hpl
    pu := hpu
    pow := pow_bound m he hel hep
    low := low_avg _ _ _ hpl.le hpu (low_mass m v)
    sub := sub_avg m v
    err := err_avg m v
    exactGood := fun _ => exact_avg m v
    goodLower := fun {_ _} hf hg {_} _ => lower_avg m v hf hg
    add := fun {_ _ _} hf hg hu {_} _ => add_avg _ hf hg hu
  }

/-- Specialize the variance budget to a suffix of length `4*m + 1`. -/
theorem exists_control (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : ℝ≥0, 0 < v ∧
      Control m (realLaw (mixture ((m:ℝ)+2) v)) (goodLaw m v) (bad m v) ((1-bad m v)/2) ∧
      (1 + (4*(m:ℝ)+1) * 2^(2*(m+1))) * bad m v ≤ δ/4 := by
  obtain ⟨v, hv, hb⟩ := exists_variance (m+1) (4*m+1) (by omega) δ hδ
  push_cast at hb
  have he := (bad_le m v).trans hb
  refine ⟨v, hv, control m v (he.trans (min_le_left _ _)), ?_⟩
  have he' := he.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at he'
  rw [le_div_iff₀ (by norm_num)]
  linarith only [he']

end EqualNoise
