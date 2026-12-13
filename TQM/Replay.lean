import Release

/-! Runtime integration check of the calibrated rule at N = 400.
This uses ordinary execution. No theorem is admitted from these results. -/
open TQM

def demo : IO Unit := do
  let b := Release.budget 190 40 10
  let proposal := Stages.makePlan 190 b 191
  let steps := Release.schedule 400 ⟨190,40,10,proposal⟩
  unless steps == [81,123,152,168,176,182,185,186,187,188,190] do
    throw (IO.userError s!"Calibration failed or schedule differed: {steps}")
  unless Stages.checkedPlan [80] 190 b == [] do
    throw (IO.userError "Invalid early look accepted")
  unless Stages.online steps (List.replicate 190 false) do
    throw (IO.userError "Clean path incorrectly refused")
  if Stages.online steps (List.replicate 190 true) then
    throw (IO.userError "All-defective path incorrectly accepted")
  IO.println s!"PASS rollout calibration N=400, schedule {steps}, unsafe look rejected, audit decisions checked"

#eval demo
