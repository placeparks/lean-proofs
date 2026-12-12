import NoiseLaw
import RealPairs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The finite independent sampling experiment

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The first coordinate of a draw is the earliest new observation. Histories
store past readings in reverse chronological order. We test the newest
`m+1` readings after every draw. The test passes automatically during warmup.
Fubini's theorem identifies the iterated one-step computation with the
probability of this event under the finite product measure.
-/

open MeasureTheory EqualSmooth EqualNoise
open scoped NNReal

noncomputable section
namespace EqualProduct

variable {m : ℕ} (C : Chart m)

/-- Every complete moving window passes as the observations arrive. -/
def Survives : (N : ℕ) → Hist → (Fin N → ℝ) → Prop
  | 0, _, _ => True
  | N+1, h, x =>
    pass C (x 0 :: h) ∧ Survives N (x 0 :: h) (fun i => x i.succ)

theorem survives_iff_prefixes (N : ℕ) (h : Hist) (x : Fin N → ℝ) :
    Survives C N h x ↔
      ∀ i, i < N → pass C (((List.ofFn x).take (i+1)).reverse ++ h) := by
  induction N generalizing h with
  | zero => simp [Survives]
  | succ N ih =>
    rw [Survives, ih]
    constructor
    · rintro ⟨h0, ht⟩ i hi
      cases i with
      | zero => simpa [List.ofFn_succ] using h0
      | succ i =>
        simpa [List.ofFn_succ, List.take_succ_cons] using ht i (Nat.lt_of_succ_lt_succ hi)
    · intro hs
      constructor
      · simpa [List.ofFn_succ] using hs 0 (Nat.succ_pos N)
      · intro i hi
        simpa [List.ofFn_succ, List.take_succ_cons] using hs (i+1) (Nat.succ_lt_succ hi)

/-- At time `j`, take the first `j` observations, reverse them, and use the
first `m+1` entries of that list, with the newest weight first. -/
theorem survives_iff_windows (N : ℕ) (x : Fin N → ℝ) :
    Survives C N [] x ↔ ∀ j, m+1 ≤ j → j ≤ N →
      dot C.w (((List.ofFn x).take j).reverse.take (m+1)) ≤ (m:ℝ)+2+1/2 := by
  rw [survives_iff_prefixes]
  simp only [List.append_nil, pass, List.length_reverse, List.length_take, List.length_ofFn]
  constructor
  · intro hs j hj hjN
    cases j with
    | zero => omega
    | succ i => exact hs i (by omega) (by omega)
  · intro hs i hi hi'
    exact hs (i+1) (by omega) (by omega)

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_dot (w : ℕ → ℝ) (k : ℕ) (h : List (Ω → ℝ))
    (hh : ∀ f ∈ h, Measurable f) :
    Measurable (fun ω => dot w ((h.map (fun f => f ω)).take k)) := by
  induction h generalizing w k with
  | nil => simp [dot, measurable_const]
  | cons a h ih =>
    cases k with
    | zero => simp [dot, measurable_const]
    | succ k =>
      simp only [List.map_cons, List.take_succ_cons, dot]
      exact (measurable_const.mul (hh a (by simp))).add
        (ih _ _ fun f hf => hh f (List.mem_cons_of_mem _ hf))

private theorem measurable_pass (h : List (Ω → ℝ)) (hh : ∀ f ∈ h, Measurable f) :
    MeasurableSet {ω | pass C (h.map (fun f => f ω))} := by
  by_cases hl : m+1 ≤ h.length
  · simp only [pass, List.length_map, hl, true_implies]
    exact measurableSet_le (measurable_dot _ _ h hh) measurable_const
  · simp [pass, hl]

private theorem measurable_survives_aux (N : ℕ) (h : List (Ω → ℝ)) (x : Fin N → Ω → ℝ)
    (hh : ∀ f ∈ h, Measurable f) (hx : ∀ i, Measurable (x i)) :
    MeasurableSet {ω | Survives C N (h.map (fun f => f ω)) (fun i => x i ω)} := by
  induction N generalizing h with
  | zero => simp [Survives]
  | succ N ih =>
    have hh' : ∀ f ∈ x 0 :: h, Measurable f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hmem
      · exact hx 0
      · exact hh f hmem
    exact (measurable_pass C _ hh').inter
      (ih _ (fun i => x i.succ) hh' fun i => hx i.succ)

theorem measurable_survives (N : ℕ) (h : Hist) :
    MeasurableSet {x | Survives C N h x} := by
  let hs := h.map (fun a => fun _ : Fin N → ℝ => a)
  have hh : ∀ f ∈ hs, Measurable f := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact measurable_const
  simpa [hs, Function.comp_def] using
    measurable_survives_aux C N hs (fun i x => x i) hh (fun i => measurable_pi_apply i)

end Measurability

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Split off the first sample from a product of identical real laws. -/
theorem integral_succ (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin (n+1) => μ))) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ a, ∫ y, f (Fin.cons a y) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← hp.integral_comp' f]
  have hi := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  simp only [Function.comp_def] at hi
  rw [integral_prod _ hi]
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

theorem run_eq (N : ℕ) (h : Hist) :
    run C (realLaw μ) N h =
      (Measure.pi (fun _ : Fin N => μ)).real {x | Survives C N h x} := by
  induction N generalizing h with
  | zero =>
    simp only [Survives, Set.setOf_true, measureReal_univ_eq_one]
    rfl
  | succ N ih =>
    have hs := measurable_survives C (N+1) h
    have hi : Integrable ({x | Survives C (N+1) h x}.indicator (1 : (Fin (N+1) → ℝ) → ℝ))
        (Measure.pi (fun _ : Fin (N+1) => μ)) :=
      (integrable_const (1 : ℝ)).indicator hs
    rw [← integral_indicator_one hs, integral_succ μ N _ hi, run_succ]
    change (∫ a, reward C (run C (realLaw μ) N) h a ∂μ) = _
    apply integral_congr_ae
    apply ae_of_all
    intro a
    by_cases ha : pass C (a::h)
    · rw [reward, if_pos ha, ih, ← integral_indicator_one (measurable_survives C N _)]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have heq : Survives C (N+1) h (Fin.cons a y) ↔ Survives C N (a::h) y := by
        simp [Survives, ha]
      simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
      by_cases hy : Survives C N (a::h) y
      · exact (if_pos hy).trans (if_pos (heq.mpr hy)).symm
      · exact (if_neg hy).trans (if_neg (mt heq.mp hy)).symm
    · simp [reward, Set.indicator, Survives, Fin.cons_zero, Fin.cons_succ, ha]

/-- In particular, starting with no preloaded observations gives exactly
the probability that all complete windows in the independent sample pass. -/
theorem survival_eq (N : ℕ) :
    prob C (realLaw μ) N =
      (Measure.pi (fun _ : Fin N => μ)).real {x | Survives C N [] x} :=
  run_eq C μ N []

/-- Any finite choice of positive-radius neighborhoods, in particular
the configurations witnessing coordinate influence, has positive mass. -/
theorem box_pos (H : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (N : ℕ)
    (a : Fin N → ℝ) (r : ℝ) (hr : 0 < r) :
    0 < (Measure.pi (fun _ : Fin N => mixture H v)).real {x | ∀ i, |x i - a i| ≤ r} := by
  have hs : {x : Fin N → ℝ | ∀ i, |x i - a i| ≤ r} =
      Set.pi Set.univ (fun i => {z | |z - a i| ≤ r}) := by
    ext x
    simp [Set.mem_pi]
  rw [hs, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => neighborhood_pos H v hv (a i) r hr

#print axioms survives_iff_windows
#print axioms survival_eq
#print axioms box_pos

end EqualProduct

/-! # Two-reading windows on independent finite samples

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The event below uses the actual adjacent coordinates of a product sample.
We identify its probability with the recursion used for the two ceilings.
-/

open EqualProduct
namespace EqualRealPairs

/-- Every adjacent pair among n+1 readings has sum at most c. -/
def PassPairs (c : ℝ) (n : ℕ) (x : Fin (n+1) → ℝ) : Prop :=
  ∀ i : Fin n, x i.castSucc + x i.succ ≤ c

theorem measurable_passPairs (c : ℝ) (n : ℕ) : MeasurableSet {x | PassPairs c n x} := by
  unfold PassPairs
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i =>
    measurableSet_le ((measurable_pi_apply i.castSucc).add (measurable_pi_apply i.succ))
      measurable_const)

private theorem fixed_start (c : ℝ) (n : ℕ) (a : ℝ) :
    MeasurableSet {x : Fin n → ℝ | PassPairs c n (Fin.cons a x)} := by
  have h : Measurable (fun x : Fin n → ℝ => (Fin.cons a x : Fin (n+1) → ℝ)) := by
    apply measurable_pi_iff.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j
  exact (measurable_passPairs c n).preimage h

private theorem first_pair (c : ℝ) (n : ℕ) (a b : ℝ) (y : Fin n → ℝ) :
    PassPairs c (n+1) (Fin.cons a (Fin.cons b y)) ↔
      a+b ≤ c ∧ PassPairs c n (Fin.cons b y) := by
  unfold PassPairs
  rw [Fin.forall_fin_succ]
  simp only [← Fin.succ_castSucc, Fin.castSucc_zero, Fin.cons_succ, Fin.cons_zero]

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)

private theorem paths_product (n : ℕ) (a : ℝ) :
    paths μ c n a =
      (Measure.pi (fun _ : Fin n => μ)).real {x | PassPairs c n (Fin.cons a x)} := by
  induction n generalizing a with
  | zero => simp [paths, PassPairs]
  | succ n ih =>
    classical
    have hs := fixed_start c (n+1) a
    have hi : Integrable
        ({x | PassPairs c (n+1) (Fin.cons a x)}.indicator (1 : (Fin (n+1) → ℝ) → ℝ))
        (Measure.pi (fun _ : Fin (n+1) => μ)) :=
      (integrable_const (1 : ℝ)).indicator hs
    rw [paths, step, ← integral_indicator_one hs, integral_succ μ n _ hi]
    apply integral_congr_ae
    apply ae_of_all
    intro b
    by_cases hab : a+b ≤ c
    · simp only [pass, if_pos hab, one_mul]
      rw [ih, ← integral_indicator_one (fixed_start c n b)]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have hpair : PassPairs c (n+1) (Fin.cons a (Fin.cons b y)) ↔
          PassPairs c n (Fin.cons b y) := (first_pair c n a b y).trans (and_iff_right hab)
      simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
      exact if_congr hpair.symm rfl rfl
    · simp [pass, Set.indicator, first_pair, hab]

theorem p_eq_product (n : ℕ) :
    p μ c n = (Measure.pi (fun _ : Fin (n+1) => μ)).real {x | PassPairs c n x} := by
  have hs := measurable_passPairs c n
  have hi : Integrable ({x | PassPairs c n x}.indicator (1 : (Fin (n+1) → ℝ) → ℝ))
      (Measure.pi (fun _ : Fin (n+1) => μ)) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [p, ← integral_indicator_one hs, integral_succ μ n _ hi]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  rw [paths_product, ← integral_indicator_one (fixed_start c n a)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]

#print axioms measurable_passPairs
#print axioms p_eq_product
end EqualRealPairs
