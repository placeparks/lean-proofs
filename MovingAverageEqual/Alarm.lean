import Product
import RealMean
import Mathlib.Data.List.OfFn

/-! # Actual first alarms on independent finite samples

Each mass is computed on exactly the observations through that alarm.
Projecting away the last observation preserves the earlier survival law.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

noncomputable section
open MeasureTheory EqualSmooth EqualNoise
namespace EqualProduct
variable {m : ℕ} (C : Chart m)

def earlier {N : ℕ} (x : Fin (N+1) → ℝ) := fun i : Fin N => x i.castSucc

/-- On a sample of N+1 readings the last reading is the first to trigger an alarm. -/
def Alarm (N : ℕ) (x : Fin (N+1) → ℝ) : Prop :=
  Survives C N [] (earlier x) ∧ ¬Survives C (N+1) [] x

theorem append_test (N : ℕ) (x : Fin (N+1) → ℝ) :
    Survives C (N+1) [] x ↔
      Survives C N [] (earlier x) ∧ pass C (List.ofFn x).reverse := by
  rw [survives_iff_prefixes, survives_iff_prefixes]
  have htake (i : ℕ) (hi : i ≤ N) :
      (List.ofFn x).take i = (List.ofFn (earlier x)).take i := by
    rw [List.ofFn_succ' x, List.concat_eq_append, List.take_append_of_le_length
      (by rw [List.length_ofFn]; exact hi)]
    rfl
  have hall : (List.ofFn x).take (N+1) = List.ofFn x :=
    List.take_of_length_le (by rw [List.length_ofFn])
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← htake _ hi]
      exact h i (by omega)
    · simpa only [hall, List.append_nil] using h N (by omega)
  · rintro ⟨h,hx⟩ i hi
    by_cases hh : i < N
    · rw [htake _ hh]
      exact h i hh
    · have : i = N := by omega
      subst i
      simpa only [hall, List.append_nil] using hx

theorem alarm_iff (n : ℕ) (x : Fin (m+n+1) → ℝ) :
    Alarm C (m+n) x ↔ Survives C (m+n) [] (earlier x) ∧
      (m:ℝ)+2+1/2 < dot C.w ((List.ofFn x).reverse.take (m+1)) := by
  have hlen : m+1 ≤ (List.ofFn x).reverse.length := by
    rw [List.length_reverse, List.length_ofFn]; omega
  rw [Alarm, append_test]
  simp only [pass, hlen, true_implies, not_and, not_le]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem earlier_eq (N : ℕ) :
    (Measure.pi (fun _ : Fin (N+1) => μ)).real {x | Survives C N [] (earlier x)} =
      (Measure.pi (fun _ : Fin N => μ)).real {x | Survives C N [] x} := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) (Fin.last N)
  have he := h.measureReal_preimage
    ((MeasurableSet.univ.prod (measurable_survives C N [])).nullMeasurableSet)
  rw [measureReal_prod_prod, measureReal_univ_eq_one, one_mul] at he
  refine Eq.trans ?_ he
  congr 1
  ext x
  change Survives C N [] (earlier x) ↔
    (x (Fin.last N) ∈ Set.univ ∧ Survives C N [] (fun i => x ((Fin.last N).succAbove i)))
  simp only [Set.mem_univ, true_and, Fin.succAbove_last]
  rfl

theorem alarm_eq (n : ℕ) :
    firstMass (survival C (realLaw μ)) n =
      (Measure.pi (fun _ : Fin (m+n+1) => μ)).real {x | Alarm C (m+n) x} := by
  have hsub : {x | Survives C (m+n+1) [] x} ⊆
      {x | Survives C (m+n) [] (earlier x)} :=
    fun x hx => ((append_test C _ x).mp hx).1
  unfold firstMass survival
  rw [← Nat.add_assoc, survival_eq, survival_eq, ← earlier_eq,
    ← measureReal_diff hsub (measurable_survives C _ [])]
  rfl

#print axioms alarm_iff
#print axioms alarm_eq
end EqualProduct
