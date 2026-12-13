import Capacity

/-! # Avoid starting an audit that cannot pass within its capacity
The shortcut is exact for every audit path, even with unsorted thresholds.
Research direction by Hannan Shoukat. Formalization by OpenAI Codex. -/
namespace TQM.Effort
open Final Release Program Stages

def screen (steps : List ℕ) (k : ℕ) (w : List Bool) : Bool :=
  if steps.all (fun n => decide (k < n)) then false else online steps (w.take k)

theorem same_decision (steps : List ℕ) (k : ℕ) (w : List Bool) :
    screen steps k w = online steps (w.take k) := by
  unfold screen
  split
  next h =>
    symm
    apply Bool.eq_false_iff.mpr
    intro hp
    rw [online, onlineFrom_iff] at hp
    obtain ⟨i,hi,t,he,ht⟩ := hp
    have hm : t ∈ steps := List.mem_of_getElem? he
    have htk : k < t := of_decide_eq_true (List.all_eq_true.mp h t hm)
    rw [List.length_take] at hi
    omega
  next => rfl

noncomputable def approvalFast (l : Log) (k : ℕ) :=
  Permutation.prob l.labels
    (screen (schedule 400 (manifest l.m l.c l.t)) k)

theorem same_probability (l : Log) (k : ℕ) :
    approvalFast l k = Capacity.limited l (fun _ => k) := by
  unfold approvalFast Capacity.limited
  exact congrArg (Permutation.prob l.labels)
    (funext (same_decision (schedule 400 (manifest l.m l.c l.t)) k))

theorem both_fast (os : List Potential) (hn : os.length ≤ 400)
    (L : List Bool → Log) (k : ℕ)
    (hc : ∀ s, s.length = os.length → (L s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (L s).t + hidden (L s)) :
    (Null 4 1 os → fair os.length (fun s => approvalFast (L s) k) ≤ 1 / 20) ∧
    (∀ s, s.length = os.length →
      Power.pass (observed false os s) (observed true os s) = false →
      approvalFast (L s) k ≤ 1 / 20) := by
  simp only [same_probability]
  exact Capacity.both_limited os hn L (fun _ _ => k) hc ht

#print axioms same_decision
#print axioms same_probability
#print axioms both_fast
end TQM.Effort
