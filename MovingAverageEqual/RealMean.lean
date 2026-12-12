import Reversal
import RealTail

/-! # Both reversals for a real moving-sum chart

The first complete window has index one. The mean is computed from the
probability mass at each first alarm, with a summability proof.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

noncomputable section
namespace EqualSmooth
open EqualLimit

/-- The mass assigned to an alarm at window n+1. -/
def firstMass (f : ℕ → ℝ) (n : ℕ) := f n - f (n+1)
def proposed (f : ℕ → ℝ) (m : ℕ) :=
  (∑ i ∈ Finset.range m, f i) + f m ^ 2 / (f m - f (m+1))
def moment (f : ℕ → ℝ) := ∑' n : ℕ, ((n:ℝ)+1) * firstMass f n

structure Reverses (m : ℕ) (f : ℕ → ℝ) : Prop where
  initial : f 0 = 1
  positive : ∀ n, 0 < f n
  decreasing : Antitone f
  drop : f (m+1) < f m
  margin : 0 < delta m / 2
  ratio : ∀ n ≥ m+1, f (m+1) / f m + delta m / 2 < f (n+1) / f n
  total : (∑' n, firstMass f n) = 1
  finite : Summable (fun n : ℕ => ((n:ℝ)+1) * firstMass f n)
  tail : Summable f ∧ moment f = ∑' n, f n
  mean : proposed f m + delta m / 2 * f (m+1) < moment f

theorem Reverses.strict {m : ℕ} {f : ℕ → ℝ} (r : Reverses m f) :
    (∀ n ≥ m+1, f (m+1) / f m < f (n+1) / f n) ∧ proposed f m < moment f :=
  ⟨fun n hn => (lt_add_of_pos_right _ r.margin).trans (r.ratio n hn),
    (lt_add_of_pos_right _ (mul_pos r.margin (r.positive _))).trans r.mean⟩

variable {m : ℕ} (C : Chart m) {L G : Law} {e p : ℝ}

theorem real_reversals (ct : Control m L G e p) (hm : 2 ≤ m)
    (he : eta m e ≤ delta m / 4) : Reverses m (survival C L) := by
  let f := survival C L
  have hp : ∀ n, 0 < f n := fun n => prob_pos C ct (m+n)
  have hb : ∀ n, f n ∈ Set.Icc (0:ℝ) 1 := fun n => prob_bound C L (m+n)
  have ha : Antitone f := fun _ _ h => prob_anti C L (Nat.add_le_add_left h m)
  have hi : f 0 = 1 := run_init C L ct.prob m [] (by simp)
  have hr : f (m+1) < f m := reference_drop C ct hm he
  have hc := hr.trans_le (hb m).2
  have hd : 0 < delta m / 2 := half_pos (delta_pos m hm)
  have hs : Summable f := by
    apply finite_wait_factor f hb ha (m+(m+1)) (by omega) (f (m+1)) hc (hp _).le
    intro n
    unfold f survival
    rw [← Nat.add_assoc]
    exact prob_sub C L _ _
  have hratio := reversed_ratio C ct hm he
  obtain ⟨hfin, hmoment⟩ := moment_eq f hs (fun n => (hp n).le) ha
  have hsum := mean_lower f hs hp m hr _ hd hratio
  exact ⟨hi, hp, ha, hr, hd, hratio, (mass_eq f hs).trans hi, hfin,
    ⟨hs, hmoment⟩, hsum.trans_eq hmoment.symm⟩

#print axioms real_reversals
#print axioms Reverses.strict
end EqualSmooth
