import Program
import Permutation

/-! # End-to-end risk over random assignments and random audit permutations

The raw inputs are fixed potential defects and the frozen report and audit
labels for each assignment. The randomized steps are the independent arm
coins and a uniform permutation of the treated-pass IDs. The procedure
checks calibration, plans all inspection thresholds and makes the actual
online decision. Neither theorem requires any precomputed risk bound.

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.
-/
namespace TQM.Final
open Program Release

/-- Pass records may be arbitrarily mislabeled before their audit. True in
labels means an inspector would find a defect on that record. -/
structure Log where
  m : ℕ
  c : ℕ
  t : ℕ
  labels : Fin m → Bool

def hidden (l : Log) : ℕ := (List.ofFn l.labels).count true

def record (l : Log) := manifest l.m l.c l.t

noncomputable def approval (N : ℕ) (l : Log) :=
  Permutation.prob l.labels (run N l.m l.c l.t)

theorem approval_eq (N : ℕ) (l : Log) :
    approval N l = risk N (record l) (hidden l) :=
  Permutation.uniform l.labels rfl _

theorem hidden_le (l : Log) : hidden l ≤ (record l).m := by
  change (List.ofFn l.labels).count true ≤ l.m
  simpa only [List.length_ofFn] using List.count_le_length (a := true) (l := List.ofFn l.labels)

/-- Protection against converting a full-information failure into a pass
by omitting defects. No causal null or calibration result is assumed. -/
theorem reporting (N : ℕ) (l : Log) (C T : ℕ) (hc : l.c ≤ C) (ht : T ≤ l.t+hidden l)
    (hf : Power.pass C T = false) : approval N l ≤ 1 / 20 := by
  rw [approval_eq]
  exact guard_fixed N (record l) _ _ _ (hidden_le l) hc ht hf

/-- For the 400-opportunity design the probability of giving credit
under the causal null is at most five percent. For each assignment whose
truthful screen fails, the probability of changing the decision by
incomplete reporting is separately at most five percent. -/
theorem both_guarantees (os : List Potential) (hn : os.length ≤ 400)
    (L : List Bool → Log)
    (hc : ∀ s, s.length = os.length → (L s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (L s).t + hidden (L s)) :
    (Null 4 1 os → fair os.length (fun s => approval 400 (L s)) ≤ 1 / 20) ∧
    (∀ s, s.length = os.length →
      Power.pass (observed false os s) (observed true os s) = false →
      approval 400 (L s) ≤ 1 / 20) := by
  have h := guarantees 400 os hn (fun s => record (L s)) (fun s => hidden (L s))
    (fun s _ => hidden_le (L s)) hc ht
  simp only [approval_eq]
  exact ⟨h.2,h.1⟩

#print axioms approval_eq
#print axioms reporting
#print axioms both_guarantees
end TQM.Final
