import Forget

/-! # Replacing a suffix by good readings

The hybrid expectation retains all readings in the prefix and kills a path
whenever a noise in the suffix is bad. It does not renormalize the path.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/
noncomputable section
namespace EqualSmooth

variable {m : ℕ} (C : Chart m) {L G : Law} {e p : ℝ} (ct : Control m L G e p)

def hybrid (L G : Law) (i t : ℕ) := walk C L i (run C G t) []

include ct

theorem walk_offset (i : ℕ) {f g : Pay} (hf : Stable f) (hg : Stable g)
    {d : ℝ} (hd : 0 ≤ d) (hle : ∀ h, f h ≤ g h + d) (h : Hist) :
    walk C L i f h ≤ walk C L i g h + d * run C L i h := by
  induction i generalizing h with
  | zero => simpa [run, walk] using hle h
  | succ i ih =>
    rw [walk, walk, run_succ]
    apply ct.add (reward_test C (walk_stable C L i hf) h)
      (reward_test C (walk_stable C L i hg) h)
      (reward_test C (run_stable C L i) h) hd
    intro x
    unfold reward
    split
    · exact ih _
    · simp

theorem run_good_le (t : ℕ) (h : Hist) : run C G t h ≤ run C L t h := by
  induction t generalizing h with
  | zero => exact le_rfl
  | succ t ih =>
    rw [run_succ, run_succ]
    have hg := reward_test C (run_stable C G t) h
    apply (ct.sub hg).trans (L.mono hg (reward_test C (run_stable C L t) h) ?_)
    intro x
    unfold reward
    split
    · exact ih _
    · exact le_rfl

theorem hybrid_le (i t : ℕ) : hybrid C L G i t ≤ prob C L (i+t) := by
  unfold hybrid prob
  rw [run_add]
  simpa using walk_scale C L i (run_stable C G t) (run_stable C L t)
    zero_le_one (fun h => by simpa using run_good_le C ct t h) []

theorem hybrid_step (i t : ℕ) :
    hybrid C L G (i+1) t ≤ hybrid C L G i (t+1) + e * prob C L t * prob C L i := by
  unfold hybrid
  rw [walk_add]
  apply walk_offset C ct i (step_stable C L (run_stable C G t))
    (run_stable C G (t+1)) (mul_nonneg ct.ep (prob_bound C L t).1) _ []
  intro h
  apply ct.err (reward_test C (run_stable C G t) h)
  intro x
  unfold reward
  split
  · exact (run_good_le C ct _ _).trans (run_bound C L _ _)
  · exact (prob_bound C L t).1

def amp (m : ℕ) : ℝ := 2^(2*(m+1))
def cost (m : ℕ) (t : ℕ) (e : ℝ) : ℝ := t * amp m * e
def eta (m : ℕ) (e : ℝ) : ℝ := (1 + (4*(m:ℝ)+1) * amp m) * e

theorem cost_nonneg (t : ℕ) : 0 ≤ cost m t e := by
  unfold cost amp
  have := ct.ep
  positivity

theorem cost_le (t : ℕ) (ht : t ≤ 4*m+1) : cost m t e + e ≤ eta m e := by
  have ht' : (t:ℝ) ≤ 4*(m:ℝ)+1 := by exact_mod_cast ht
  have ha : 0 ≤ amp m := by unfold amp; positivity
  unfold cost eta
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' ha) ct.ep]

theorem hybrid_loss
    (hs : ∀ i j, prob C L i * prob C L j ≤ amp m * prob C L (i+1+j))
    (i t : ℕ) :
    prob C L (i+t) ≤ hybrid C L G i t + cost m t e * prob C L (i+t) := by
  induction t generalizing i with
  | zero => simp [hybrid, cost, prob, run, walk]
  | succ t ih =>
    rw [show i+t.succ = i+1+t by omega]
    have hs' := mul_le_mul_of_nonneg_left (hs i t) ct.ep
    have hi := ih (i+1)
    have hstep := hybrid_step C ct i t
    unfold cost at *
    rw [Nat.cast_succ]
    linarith only [hi, hstep, hs']

end EqualSmooth
