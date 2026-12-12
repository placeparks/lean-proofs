import RealTail
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Span two, including arbitrary atomic or continuous input laws

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Let μ be any probability measure on the real line. Given the initial
reading x, each step integrates over the next independent μ-draw y,
requiring x + y ≤ c. Integrating over x gives survival of n full windows.

The comparison never divides by the probability of a truncated interval.
The two symmetrizations below work even when this probability is zero.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace EqualRealPairs

private structure Bounded {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

private theorem Bounded.int {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (h : Bounded f) {ν : Measure α} [IsFiniteMeasure ν] : Integrable f ν := by
  apply (integrable_const (μ := ν) (1 : ℝ)).mono' h.meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h.pos x)] using h.le x

private theorem Bounded.mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (h : Bounded f) (k : Bounded g) : Bounded (fun x => f x * g x) :=
  ⟨h.meas.mul k.meas, fun x => mul_nonneg (h.pos x) (k.pos x),
   fun x => by simpa only [one_mul] using mul_le_mul (h.le x) (k.le x) (k.pos x) zero_le_one⟩

private theorem Bounded.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℝ} {g : β → α} (h : Bounded f) (k : Measurable g) :
    Bounded (fun x => f (g x)) :=
  ⟨h.meas.comp k, fun x => h.pos (g x), fun x => h.le (g x)⟩

private theorem cross {ν : Measure ℝ} {a b d e : ℝ → ℝ}
    (ha : Integrable a ν) (hb : Integrable b ν) (hd : Integrable d ν) (he : Integrable e ν)
    (h : ∀ i j, i ≤ j → a i * b j + a j * b i ≤ d i * e j + d j * e i) :
    (∫ i, a i ∂ν) * (∫ i, b i ∂ν) ≤ (∫ i, d i ∂ν) * (∫ i, e i ∂ν) := by
  have allPairs : ∀ i j, a i * b j + a j * b i ≤ d i * e j + d j * e i := by
    intro i j
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [add_comm, add_comm (d i * e j)]
      exact h j i hji
  have line (i : ℝ) :
      a i * (∫ j, b j ∂ν) + (∫ j, a j ∂ν) * b i ≤
      d i * (∫ j, e j ∂ν) + (∫ j, d j ∂ν) * e i := by
    have z := integral_mono ((hb.const_mul (a i)).add (ha.mul_const (b i)))
      ((he.const_mul (d i)).add (hd.mul_const (e i))) (fun j => allPairs i j)
    simp only [Pi.add_apply] at z
    rw [integral_add (hb.const_mul _) (ha.mul_const _),
        integral_add (he.const_mul _) (hd.mul_const _)] at z
    simpa only [integral_const_mul, integral_mul_const] using z
  have z := integral_mono ((ha.mul_const (∫ j, b j ∂ν)).add (hb.const_mul (∫ j, a j ∂ν)))
    ((hd.mul_const (∫ j, e j ∂ν)).add (he.const_mul (∫ j, d j ∂ν))) line
  simp only [Pi.add_apply] at z
  rw [integral_add (ha.mul_const _) (hb.const_mul _),
      integral_add (hd.mul_const _) (he.const_mul _)] at z
  simp only [integral_const_mul, integral_mul_const] at z
  linarith

def pass (c x y : ℝ) : ℝ := if x+y ≤ c then 1 else 0

private theorem ok {α : Type*} [MeasurableSpace α] (c : ℝ) {x y : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Bounded (fun i => pass c (x i) (y i)) := by
  refine ⟨Measurable.ite (measurableSet_le (hx.add hy) measurable_const)
    measurable_const measurable_const, ?_, ?_⟩
  · intro i
    unfold pass
    split <;> simp
  · intro i
    unfold pass
    split <;> simp

variable (μ : Measure ℝ) (c : ℝ)

def step (f : ℝ → ℝ) (x : ℝ) := ∫ y, pass c x y * f y ∂μ

def paths : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => step μ c (paths n)

/-- Probability of the first n complete two-reading sums being at most c. -/
def p (n : ℕ) : ℝ := ∫ x, paths μ c n x ∂μ

/-- The same newest-first history convention as the longer charts in
`Evolution`. The initial reading alone cannot trigger an alarm. -/
def accepted : List ℝ → Bool
  | y::x::_ => decide (x+y ≤ c)
  | _ => true

def run : ℕ → List ℝ → ℝ
  | 0, _ => 1
  | n+1, h => ∫ y, if accepted c (y::h) then run n (y::h) else 0 ∂μ

theorem run_cons (n : ℕ) (x : ℝ) (h : List ℝ) :
    run μ c n (x::h) = paths μ c n x := by
  induction n generalizing x h with
  | zero => rfl
  | succ n ih =>
    rw [run, paths, step]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : x+y ≤ c <;> simp [accepted, pass, hy, ih]

/-- Counting n completed windows is exactly counting n+1 readings. -/
theorem p_eq_run (n : ℕ) : p μ c n = run μ c (n+1) [] := by
  simp [run, accepted, p, run_cons]

variable [IsProbabilityMeasure μ]

private theorem bounds (n : ℕ) :
    Bounded (paths μ c n) ∧ Antitone (paths μ c n) := by
  induction n with
  | zero =>
    exact ⟨⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩,
      fun _ _ _ => le_rfl⟩
  | succ n ih =>
    have h (x : ℝ) : Bounded (fun y => pass c x y * paths μ c n y) :=
      (ok c (measurable_const (a := x)) measurable_id).mul ih.1
    have anti : Antitone (paths μ c (n+1)) := by
      intro x y hxy
      apply integral_mono (h y).int (h x).int
      intro z
      apply mul_le_mul_of_nonneg_right _ (ih.1.pos z)
      unfold pass
      by_cases hy : y+z ≤ c
      · have hx : x+z ≤ c := by linarith
        simp [hy, hx]
      · by_cases hx : x+z ≤ c <;> simp [hy, hx]
    refine ⟨⟨anti.measurable, fun x => integral_nonneg ((h x).pos), ?_⟩, anti⟩
    intro x
    calc
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono (h x).int (integrable_const _) (h x).le
      _ = 1 := by simp

private theorem shift {f g : ℝ → ℝ} (hf : Bounded f) (hg : Bounded g) :
    (∫ x, step μ c f x * g x ∂μ) = ∫ y, f y * step μ c g y ∂μ := by
  let F := fun (x y : ℝ) => pass c x y * f y * g x
  have h : Integrable (Function.uncurry F) (μ.prod μ) :=
    (((ok c measurable_fst measurable_snd).mul
      (hf.comp measurable_snd)).mul (hg.comp measurable_fst)).int
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by simp only [F, step, integral_mul_const]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap h
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      dsimp only [step]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [F, pass]
      rw [add_comm x y]
      ring

theorem p_split (n k : ℕ) :
    p μ c (n+k) = ∫ x, paths μ c n x * paths μ c k x ∂μ := by
  induction k generalizing n with
  | zero => simp [p, paths]
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega, ih (n+1)]
    exact shift μ c (bounds μ c n).1 (bounds μ c k).1

private theorem nested (x y : ℝ) (hxy : x ≤ y) :
    paths μ c 2 x * paths μ c 1 y ≤ paths μ c 1 x * paths μ c 2 y := by
  have each (z : ℝ) (n : ℕ) : Integrable (fun i => pass c z i * paths μ c n i) μ :=
    ((ok c (measurable_const (a := z)) measurable_id).mul (bounds μ c n).1).int
  apply cross (each x 1) (each y 0) (each x 0) (each y 1)
  intro i j hij
  have hf := (bounds μ c 1).2 hij
  simp only [paths.eq_1, mul_one]
  by_cases a : y+j ≤ c
  · have b : x+j ≤ c := by linarith
    have d : y+i ≤ c := by linarith
    have e : x+i ≤ c := by linarith
    simp only [pass, if_pos a, if_pos b, if_pos d, if_pos e, one_mul, mul_one]
    linarith
  · by_cases b : y+i ≤ c
    · have d : x+i ≤ c := by linarith
      by_cases e : x+j ≤ c <;> simp [pass, a, b, d, e, hf]
    · simp [pass, a, b]

/-- Equation (24) at span two, cleared of denominators. -/
theorem conditional_ceiling (n : ℕ) (hn : 1 ≤ n) :
    p μ c (n+1) * p μ c 1 ≤ p μ c n * p μ c 2 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [p_split μ c n 2, p_split μ c n 1]
    apply cross ((bounds μ c n).1.mul (bounds μ c 2).1).int (bounds μ c 1).1.int
      ((bounds μ c n).1.mul (bounds μ c 1).1).int (bounds μ c 2).1.int
    intro x y hxy
    have z := mul_nonneg (sub_nonneg.mpr ((bounds μ c n).2 hxy))
      (sub_nonneg.mpr (nested μ c x y hxy))
    linarith only [z]

theorem p_zero : p μ c 0 = 1 := by simp [p, paths]

theorem p_nonneg (n : ℕ) : 0 ≤ p μ c n := integral_nonneg (bounds μ c n).1.pos

theorem paths_antitone (n : ℕ) (x : ℝ) :
    paths μ c (n+1) x ≤ paths μ c n x := by
  induction n generalizing x with
  | zero => exact (bounds μ c 1).1.le x
  | succ n ih =>
    have h (j : ℕ) : Integrable (fun i => pass c x i * paths μ c j i) μ :=
      ((ok c (measurable_const (a := x)) measurable_id).mul (bounds μ c j).1).int
    apply integral_mono (h (n+1)) (h n)
    intro y
    exact mul_le_mul_of_nonneg_left (ih y)
      ((ok c (measurable_const (a := x)) measurable_id).pos y)

theorem p_antitone : Antitone (p μ c) :=
  antitone_nat_of_succ_le fun n =>
    integral_mono (bounds μ c (n+1)).1.int (bounds μ c n).1.int (paths_antitone μ c n)

/-- A single pass of positive probability guarantees all conditional
ratios are defined. Splitting at the midpoint gives an integral of a square. -/
theorem p_pos (hpos : 0 < p μ c 1) (n : ℕ) : 0 < p μ c n := by
  induction n with
  | zero => rw [p_zero]; exact zero_lt_one
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact hpos
    apply lt_of_lt_of_le _ (p_antitone μ c (show n+1 ≤ n+n by omega))
    refine lt_of_le_of_ne (p_nonneg μ c _) (Ne.symm ?_)
    intro hz
    rw [p_split] at hz
    have b := (bounds μ c n).1
    have ha := (integral_eq_zero_iff_of_nonneg (b.mul b).pos (b.mul b).int).mp hz
    apply ih.ne'
    apply integral_eq_zero_of_ae
    exact ha.mono (fun x hx => by simpa [mul_eq_zero] using hx)

theorem ratio_ceiling (hpos : 0 < p μ c 1) (n : ℕ) (hn : 1 ≤ n) :
    p μ c (n+1) / p μ c n ≤ p μ c 2 / p μ c 1 := by
  rw [div_le_div_iff₀ (p_pos μ c hpos n) hpos, mul_comm (p μ c 2)]
  exact conditional_ceiling μ c n hn

/-- A nontrivial probability of passing the first window guarantees a
positive denominator in the mean bound. The first and third windows
are disjoint, so p₃ ≤ p₁², while p₂ - p₃ ≤ p₁ - p₂. -/
theorem gap_pos (hpos : 0 < p μ c 1) (hlt : p μ c 1 < 1) : p μ c 2 < p μ c 1 := by
  let f := paths μ c 1
  let g := paths μ c 2
  have hf : Bounded f := (bounds μ c 1).1
  have hg : Bounded g := (bounds μ c 2).1
  have hg' (x : ℝ) : g x ≤ p μ c 1 := by
    have h : Bounded (fun i => pass c x i) :=
      ok c (measurable_const (a := x)) measurable_id
    apply integral_mono (h.mul hf).int hf.int
    intro y
    exact mul_le_of_le_one_left (hf.pos y) (h.le y)
  have hi : p μ c 3 ≤ p μ c 1 * p μ c 1 := by
    rw [p_split μ c 1 2]
    calc
      _ ≤ ∫ x, f x * p μ c 1 ∂μ := integral_mono (hf.mul hg).int
        (hf.int.mul_const _) (fun x => mul_le_mul_of_nonneg_left (hg' x) (hf.pos x))
      _ = _ := integral_mul_const _ _
  have lo : p μ c 2 - p μ c 3 ≤ p μ c 1 - p μ c 2 := by
    have h := integral_mono (μ := μ) (((hf.mul hf).int).sub (hf.mul hg).int)
      (hf.int.sub hg.int) (fun x => by
        change f x * f x - f x * g x ≤ f x - g x
        rw [← mul_sub]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (paths_antitone μ c 1 x)) (hf.le x))
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hf.mul hf).int (hf.mul hg).int, integral_sub hf.int hg.int] at h
    have left2 := p_split μ c 1 1
    have left3 := p_split μ c 1 2
    change (∫ x, paths μ c 1 x * paths μ c 1 x ∂μ) -
      (∫ x, paths μ c 1 x * paths μ c 2 x ∂μ) ≤ p μ c 1 - p μ c 2 at h
    rw [← left2, ← left3] at h
    exact h
  linarith only [lo, hi, mul_lt_mul_of_pos_left hlt hpos]

private theorem bounded_partial (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), p μ c j) * (p μ c 1 - p μ c 2) +
      p μ c (n+1) * p μ c 1 ≤ (p μ c 1 - p μ c 2) + p μ c 1 ^ 2 := by
  induction n with
  | zero => simp [p_zero, pow_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, conditional_ceiling μ c (n+1) (by omega)]

/-- Equation (25) at span two. We include summability to rule out
any use of the default zero value of a divergent infinite sum. -/
theorem mean_ceiling (h : p μ c 2 < p μ c 1) :
    Summable (p μ c) ∧ (∑' n, p μ c n) ≤ 1 + p μ c 1 ^ 2 / (p μ c 1 - p μ c 2) := by
  have hd := sub_pos.mpr h
  have ub (n : ℕ) :
      ∑ j ∈ Finset.range n, p μ c j ≤ 1 + p μ c 1 ^ 2 / (p μ c 1 - p μ c 2) := by
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hd.le)
    | succ n =>
      rw [← sub_le_iff_le_add', le_div_iff₀ hd]
      linarith only [bounded_partial μ c n, mul_nonneg (p_nonneg μ c (n+1)) (p_nonneg μ c 1)]
  have hs := summable_of_sum_range_le (p_nonneg μ c) ub
  exact ⟨hs, hs.tsum_le_of_sum_range_le ub⟩

/-- Joint form for every real probability law with 0 < P(pass) < 1. -/
theorem both (hpos : 0 < p μ c 1) (hlt : p μ c 1 < 1) :
    (∀ n ≥ 1, p μ c (n+1) * p μ c 1 ≤ p μ c n * p μ c 2) ∧
    p μ c 2 < p μ c 1 ∧ Summable (p μ c) ∧
    (∑' n, p μ c n) ≤ 1 + p μ c 1 ^ 2 / (p μ c 1 - p μ c 2) :=
  ⟨conditional_ceiling μ c, gap_pos μ c hpos hlt, mean_ceiling μ c (gap_pos μ c hpos hlt)⟩

/-- The first alarm has total mass one and a finite first moment bounded
by the two-window estimate. Its time counts full windows starting at one. -/
theorem alarm_ceiling (hpos : 0 < p μ c 1) (hlt : p μ c 1 < 1) :
    (∑' n, (p μ c n - p μ c (n+1))) = 1 ∧
    Summable (fun n : ℕ => ((n:ℝ)+1) * (p μ c n - p μ c (n+1))) ∧
    (∑' n : ℕ, ((n:ℝ)+1) * (p μ c n - p μ c (n+1))) ≤
      1 + p μ c 1 ^ 2 / (p μ c 1 - p μ c 2) := by
  obtain ⟨hs, bound⟩ := mean_ceiling μ c (gap_pos μ c hpos hlt)
  obtain ⟨hm, eq⟩ := EqualLimit.moment_eq _ hs (p_nonneg μ c) (p_antitone μ c)
  exact ⟨(EqualLimit.mass_eq _ hs).trans (p_zero μ c), hm, eq.trans_le bound⟩

#print axioms p_eq_run
#print axioms p_split
#print axioms conditional_ceiling
#print axioms p_pos
#print axioms ratio_ceiling
#print axioms mean_ceiling
#print axioms both
#print axioms alarm_ceiling

end EqualRealPairs
