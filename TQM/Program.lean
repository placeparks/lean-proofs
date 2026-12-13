import Release
import Dominance
import Legacy

/-! # From the planner to actual clean-path power

Any external suggestion is optional. The default uses the verified greedy
planner. The rollout size limit is fixed before assignment.
Research direction by Hannan Shoukat. Formalization by OpenAI Codex.
-/

namespace TQM.Program
open Stages Release Potential

def manifest (m c t : ℕ) : Record :=
  ⟨m,c,t,makePlan m (Release.budget m c t) (m+1)⟩

def run (N m c t : ℕ) (w : List Bool) : Bool :=
  rule N (manifest m c t) w

def original (m c t : ℕ) (w : List Bool) : Bool :=
  online (makePlan m (Legacy.budget m c t) (m+1)) w

theorem checked_same (m : ℕ) (b : ℕ → ℕ) :
    checkedPlan (makePlan m b (m+1)) m b = makePlan m b (m+1) := by
  rw [checkedPlan, if_pos (makePlan_fits ..)]

theorem clean_new (N m c t : ℕ) (ok : RolloutDP.check N 1000 pay = true) :
    run N m c t (List.replicate m false) = Power.pass c t := by
  apply Bool.eq_iff_iff.mpr
  simp only [run, rule, schedule, manifest, ok, if_true, checked_same, makePlan_clean]
  rw [Release.budget, binom_eq, Nat.choose_zero_right, one_mul, Nat.add_zero]
  cases h : Power.pass c t with
  | true => simp [pay,h]
  | false =>
    simp only [pay, h, Bool.false_eq_true, if_false]
    split <;> decide

theorem clean_old (m c t : ℕ) :
    original m c t (List.replicate m false) = Power.baseline c t := by
  apply Bool.eq_iff_iff.mpr
  rw [original, makePlan_clean, Legacy.budget]
  simp only [binom_eq, Nat.choose_zero_right, Nat.add_zero]
  cases h : Power.baseline c t <;> simp

theorem keep_passes (N m c t : ℕ) (ok : RolloutDP.check N 1000 pay = true)
    (h : original m c t (List.replicate m false) = true) :
    run N m c t (List.replicate m false) = true := by
  rw [clean_new _ _ _ _ ok]
  rw [clean_old] at h
  exact Power.dominance c t h

/-- Power on the actual online, all-clean paths, with an arbitrary number
of reported treated passes for each assignment. -/
theorem power_gain (N : ℕ) (os : List Potential) (M : List Bool → ℕ)
    (ok : RolloutDP.check N 1000 pay = true)
    (hx : os.count controlOnly = 40) (hy : os.count treatedOnly = 0)
    (hz : os.count both = 40) :
    fair os.length (fun s =>
      ((run N (M s) (observed false os s) (observed true os s)
        (List.replicate (M s) false)).toNat : ℝ)) =
        649327340446148788670608 / 1208925819614629174706176 ∧
    fair os.length (fun s =>
      ((original (M s) (observed false os s) (observed true os s)
        (List.replicate (M s) false)).toNat : ℝ)) =
        284534897434952382733722 / 1208925819614629174706176 := by
  simp only [clean_new N _ _ _ ok, clean_old]
  exact Power.power_comparison os hx hy hz

#print axioms clean_new
#print axioms clean_old
#print axioms keep_passes
#print axioms power_gain
end TQM.Program
