import Power
import Audit
import Plan

/-! # Integer audit budgets for the original product rule

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.

Both limits are 1/20. There is no reserve and the target reduction
exceeds one fifth. The risk here is the exact probability over a
uniform binary audit order. No upper bound on cohort size is needed.
-/
namespace TQM.Legacy
open Stages Audit

noncomputable def g : ℝ := 2*(103/100:ℝ)^4-1
noncomputable def r : ℝ := 1+2*(1/(103/100:ℝ)-(103/100:ℝ)^4)

def num (c t : ℕ) := 62550881^c * 3557259257^t
def den (c t : ℕ) := 20 * 50000000^c * 5150000000^t

/-- Each accepted order costs one integer unit of budget. -/
def budget (m c t h : ℕ) : ℕ :=
  let w := binom m h
  if Power.baseline c (t+h) then w
  else min (w / 20) (w * num c (t+h) / den c (t+h))

theorem ratio_eq (c t : ℕ) :
    (num c t : ℝ) / den c t = 1/20 * (g^c*r^t) := by
  rw [show g = (62550881:ℝ)/50000000 by norm_num [g],
      show r = (3557259257:ℝ)/5150000000 by norm_num [r], div_pow, div_pow,
      div_mul_div_comm, div_mul_div_comm, one_mul, ← mul_assoc]
  unfold num den
  push_cast
  rfl

theorem passes (c t : ℕ) :
    Power.baseline c t = true ↔ 1 ≤ (1/20:ℝ) * (g^c*r^t) := by
  rw [Power.baseline_iff]
  change (20:ℝ) ≤ g^c*r^t ↔ _
  constructor <;> intro h <;> linarith only [h]

theorem risk_guard (steps : List ℕ) (m h c t : ℕ) (hh : h ≤ m)
    (hb : fits steps m (budget m c t) = true) :
    risk steps m h ≤ guardCap (1/20) (1/20*(g^c*r^(t+h))) := by
  unfold guardCap
  split
  next hp =>
    have hpass := (passes ..).mpr hp
    have ha := risk_le steps m h hh _ hb 1 1 (by decide)
      (by simp [budget, hpass, binom_eq])
    simpa using ha
  next hp =>
    have hfail := mt (passes c (t+h)).mp hp
    have hbudget : budget m c t h = min (m.choose h / 20)
        (m.choose h * num c (t+h) / den c (t+h)) := by
      simp [budget, hfail, binom_eq]
    refine le_min ?_ ?_
    · have ha := risk_le steps m h hh _ hb 1 20 (by decide) (by
        rw [hbudget, mul_one]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mp (min_le_left ..))
      simpa using ha
    · have hpos : 0 < den c (t+h) := by unfold den; positivity
      rw [← ratio_eq]
      apply risk_le _ _ _ hh _ hb _ _ hpos
      rw [hbudget]
      exact (Nat.le_div_iff_mul_le hpos).mp (min_le_right ..)

/-- Even off the null, a failed full-information classification can be
overturned by a conservative incomplete report with probability at most 5%. -/
theorem guard_fixed (os : List Potential) (s : List Bool) (steps : List ℕ)
    (m h c t : ℕ) (hh : h ≤ m) (hb : fits steps m (budget m c t) = true)
    (hc : c ≤ observed false os s) (ht : observed true os s ≤ t+h)
    (hf : Power.baseline (observed false os s) (observed true os s) = false) :
    risk steps m h ≤ 1/20 := by
  obtain ⟨hg,hr,hr',_⟩ := default_tilt
  have hfail : (1/20:ℝ)*evidence g r os s < 1 :=
    lt_of_not_ge (fun h => Bool.false_ne_true (hf.symm.trans ((passes ..).mpr h)))
  have hcap := guard_at_assignment g r (1/20) 0 (1/20) hg hr hr' (by norm_num)
    (by constructor <;> norm_num) os s c t h hc ht (by simpa using hfail)
  exact (risk_guard _ _ _ _ _ hh hb).trans (by simpa using hcap)

theorem guarantees (os : List Potential) (hn : Null 4 1 os)
    (C T H M : List Bool → ℕ) (steps : List Bool → List ℕ)
    (hc : ∀ s, s.length = os.length → C s ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ T s + H s)
    (hh : ∀ s, s.length = os.length → H s ≤ M s)
    (hb : ∀ s, s.length = os.length →
      fits (steps s) (M s) (budget (M s) (C s) (T s)) = true) :
    (∀ s, s.length = os.length →
      Power.baseline (observed false os s) (observed true os s) = false →
      risk (steps s) (M s) (H s) ≤ 1/20) ∧
    fair os.length (fun s => risk (steps s) (M s) (H s)) ≤ 1/20 := by
  obtain ⟨hg,hr,hr',hcurve⟩ := default_tilt
  refine ⟨fun s hs => guard_fixed os s _ _ _ _ _ (hh s hs) (hb s hs) (hc s hs) (ht s hs), ?_⟩
  apply capped_transfer 4 1 (by decide) g r (1/20) 0 hg hr hr'
    (by norm_num) (by constructor <;> norm_num)
    (by rw [pow_one]; exact hcurve.le) os hn _ C T H hc ht
  intro s hs
  have hh' := risk_guard _ _ _ _ _ (hh s hs) (hb s hs)
  simpa using hh'.trans (guard_le ..)

/-- Reject any proposed multistage schedule whose integer replay fails.
The two bounds below need no separate schedule-safety assumption. -/
noncomputable def checkedRisk (proposal : List ℕ) (m h c t : ℕ) : ℝ :=
  risk (checkedPlan proposal m (budget m c t)) m h

theorem checked_guarantees (os : List Potential) (hn : Null 4 1 os)
    (C T H M : List Bool → ℕ) (proposal : List Bool → List ℕ)
    (hc : ∀ s, s.length = os.length → C s ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ T s + H s)
    (hh : ∀ s, s.length = os.length → H s ≤ M s) :
    (∀ s, s.length = os.length →
      Power.baseline (observed false os s) (observed true os s) = false →
      checkedRisk (proposal s) (M s) (H s) (C s) (T s) ≤ 1/20) ∧
    fair os.length
      (fun s => checkedRisk (proposal s) (M s) (H s) (C s) (T s)) ≤ 1/20 :=
  guarantees os hn C T H M
    (fun s => checkedPlan (proposal s) (M s) (budget (M s) (C s) (T s)))
    hc ht hh (fun _ _ => checkedPlan_fits ..)

#print axioms ratio_eq
#print axioms risk_guard
#print axioms guard_fixed
#print axioms guarantees
#print axioms checked_guarantees
end TQM.Legacy
