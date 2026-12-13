import Audit
import RolloutDP
import Power
import Plan

/-! # End-to-end guarantees for a fixed randomized rollout and adaptive audit

The only proposed schedule that may award credit is a schedule that passes
the exact ordering counts. An invalid rollout calibration withholds credit.
The two guarantees hold independently of how candidate schedules are found.

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.
-/
namespace TQM.Release
open TQM.Potential

/-- Integer conditional budget in thousandths. -/
def pay (c t : ℕ) : ℕ :=
  if Power.pass c t then 1000 else if Power.pass c (t-1) then 50 else 1

def budget (m c t h : ℕ) : ℕ :=
  Stages.binom m h * pay c (t+h) / 1000

theorem pass_up (c t : ℕ) (h : Power.pass c t = true) :
    Power.pass (c+1) t = true := by
  simp only [Power.pass, decide_eq_true_eq] at *
  have hD : 3 ≤ 4*c-5*t := by
    by_contra! hf
    have hh := Nat.pow_le_pow_left (show 4*c-5*t ≤ 2 by omega) 2
    omega
  rw [show 4*(c+1)-5*t = 4*c-5*t+4 by omega]
  nlinarith

theorem pass_mono {c c' t t' : ℕ} (hc : c ≤ c') (ht : t' ≤ t)
    (h : Power.pass c t = true) : Power.pass c' t' = true := by
  have g : Power.pass c' t = true := by
    induction c', hc using Nat.le_induction with
    | base => exact h
    | succ n _ ih => exact pass_up n t ih
  simp only [Power.pass, decide_eq_true_eq] at *
  exact le_trans (show 52*(c'+t')+90 ≤ 52*(c'+t)+90 by omega)
    (g.trans (Nat.pow_le_pow_left (by omega) 2))

theorem pay_mono {c c' t t' : ℕ} (hc : c ≤ c') (ht : t' ≤ t) :
    pay c t ≤ pay c' t' := by
  unfold pay
  by_cases a : Power.pass c t = true
  · rw [if_pos a, if_pos (pass_mono hc ht a)]
  rw [if_neg a]
  by_cases b : Power.pass c (t-1) = true
  · rw [if_pos b, if_pos (pass_mono hc (Nat.sub_le_sub_right ht 1) b)]
    split <;> decide
  rw [if_neg b]
  split
  · decide
  · split <;> decide

theorem score_guard {c t : ℕ} (h : Power.pass c t = false) : pay c t ≤ 50 := by
  simp only [pay, h, Bool.false_eq_true, if_false]
  split <;> decide

/-- A record specifies a manifest length, conservative arm counts and
possibly an externally supplied candidate sequence of inspection thresholds. -/
structure Record where
  m : ℕ
  c : ℕ
  t : ℕ
  proposal : List ℕ

/-- If calibration or the proposal fails validation, no path can pass. -/
def schedule (N : ℕ) (r : Record) : List ℕ :=
  if RolloutDP.check N 1000 pay then
    Stages.checkedPlan r.proposal r.m (budget r.m r.c r.t)
  else []

def rule (N : ℕ) (r : Record) : List Bool → Bool :=
  Stages.online (schedule N r)

/-- Uniform risk over binary audit orders, including all allowed early stops. -/
noncomputable def risk (N : ℕ) (r : Record) (h : ℕ) :=
  ((Clean.accepted r.m h (rule N r)).card : ℝ) / (r.m.choose h : ℝ)

theorem no_credit (N : ℕ) (r : Record) (h : ℕ)
    (hf : RolloutDP.check N 1000 pay = false) : risk N r h = 0 := by
  simp [risk, rule, schedule, hf, Clean.accepted,
    Stages.online_eq_hit [] (by simp), Stages.hit]

theorem local_bound (N : ℕ) (r : Record) (h : ℕ) (hh : h ≤ r.m) :
    risk N r h ≤ (pay r.c (r.t+h) : ℝ) / 1000 := by
  by_cases he : RolloutDP.check N 1000 pay = true
  · have hc := Stages.checkedPlan_online r.proposal r.m (budget r.m r.c r.t) h hh
    have hcount : (Clean.accepted r.m h (rule N r)).card * 1000 ≤
        pay r.c (r.t+h) * r.m.choose h := by
      unfold rule schedule
      rw [if_pos he, mul_comm (pay _ _)]
      apply (Nat.mul_le_mul_right 1000 hc).trans
      rw [budget, Stages.binom_eq]
      exact Nat.div_mul_le_self _ _
    unfold risk
    apply (div_le_div_iff₀ (show (0:ℝ) < r.m.choose h by exact_mod_cast Nat.choose_pos hh)
      (by norm_num)).mpr
    exact_mod_cast hcount
  · rw [no_credit N r h (by simpa using he)]
    positivity

/-- Honest failure is determined on the complete assignment. This second
guarantee holds even outside the causal null. -/
theorem guard_fixed (N : ℕ) (r : Record) (h C T : ℕ) (hh : h ≤ r.m)
    (hc : r.c ≤ C) (ht : T ≤ r.t+h) (hf : Power.pass C T = false) :
    risk N r h ≤ 1 / 20 := by
  have hp := (pay_mono hc ht).trans (score_guard hf)
  have hp' : (pay r.c (r.t+h) : ℝ) ≤ 50 := by exact_mod_cast hp
  linarith only [hp', local_bound N r h hh]

private theorem active_le (os : List Potential) :
    os.count controlOnly + os.count treatedOnly + os.count both ≤ os.length := by
  induction os with
  | nil => simp
  | cons o os ih => cases o <;> simp [List.count_cons] <;> omega

theorem calibrated (N : ℕ) (os : List Potential) (hn : os.length ≤ N) (h0 : Null 4 1 os)
    (hcheck : RolloutDP.check N 1000 pay = true) :
    fair os.length (fun s =>
      (pay (observed false os s) (observed true os s) : ℝ) / 1000) ≤ 1 / 20 := by
  have hsize := (active_le os).trans hn
  have h := (RolloutDP.check_iff N 1000 pay).mp hcheck _ _ _ hsize h0
  have hreal : 20 * (assignmentCount pay (os.count controlOnly)
      (os.count treatedOnly) (os.count both) : ℝ) ≤
      1000*(2:ℝ)^(os.count controlOnly + os.count treatedOnly + os.count both) := by
    exact_mod_cast h
  simp only [div_eq_mul_inv, mul_comm _ (1000:ℝ)⁻¹]
  rw [fair_scale, fair_assignment]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith only [hreal]

/-- Main theorem. No hypothesis about successful calibration, audit caps,
proposal generation or the number of interim looks is required. -/
theorem guarantees (N : ℕ) (os : List Potential) (hn : os.length ≤ N)
    (R : List Bool → Record) (H : List Bool → ℕ)
    (hh : ∀ s, s.length = os.length → H s ≤ (R s).m)
    (hc : ∀ s, s.length = os.length → (R s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (R s).t + H s) :
    (∀ s, s.length = os.length →
      Power.pass (observed false os s) (observed true os s) = false →
      risk N (R s) (H s) ≤ 1 / 20) ∧
    (Null 4 1 os → fair os.length (fun s => risk N (R s) (H s)) ≤ 1 / 20) := by
  refine ⟨fun s hs hf => guard_fixed N _ _ _ _ (hh s hs) (hc s hs) (ht s hs) hf, ?_⟩
  intro h0
  cases hcheck : RolloutDP.check N 1000 pay with
  | false =>
    simp only [no_credit N _ _ hcheck]
    have hz : ∀ n, fair n (fun _ => 0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [fair, ih]
    rw [hz]
    norm_num
  | true =>
    apply le_trans _ (calibrated N os hn h0 hcheck)
    apply fair_mono
    intro s hs
    exact (local_bound N (R s) (H s) (hh s hs)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast pay_mono (hc s hs) (ht s hs))
        (by norm_num))

#print axioms pay_mono
#print axioms local_bound
#print axioms guard_fixed
#print axioms calibrated
#print axioms guarantees
end TQM.Release
