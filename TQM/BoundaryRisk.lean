import Release

/-! # Exact finite-cohort upper bounds for two null stress tests

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.

The margins count the preventable, induced and persistent defects in
that order. These are bounds on the probability of awarding credit over
all assignments and audits. The actual schedule can spend less.
-/

namespace TQM.BoundaryRisk
open Potential Release

/-- The integer weights use the verified factorial version of choose. -/
private def partialSplit (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSplit n f k + Stages.binom n k * f k (n-k)

private theorem partial_eq (n : ℕ) (f : ℕ → ℕ → ℕ) (k : ℕ) :
    partialSplit n f k = ∑ i ∈ Finset.range k, n.choose i * f i (n-i) := by
  induction k with
  | zero => simp [partialSplit]
  | succ k ih => rw [partialSplit, ih, Stages.binom_eq, Finset.sum_range_succ]

private theorem compressed (x z : ℕ) :
    assignmentCount pay x 0 z =
      partialSplit x (fun u _ =>
        partialSplit z (fun w t => pay (u+w) t) (z+1)) (x+1) := by
  simp [assignmentCount, splitSum, partial_eq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem boundary_count :
    assignmentCount pay 16 0 64 = 57053062776992120971094872 := by
  rw [compressed]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem unchanged_count :
    assignmentCount pay 0 0 80 = 7055996535693821135974036 := by
  rw [compressed]
  decide +kernel

theorem risk_le_assigned (N : ℕ) (os : List Potential)
    (R : List Bool → Record) (H : List Bool → ℕ)
    (hh : ∀ s, s.length = os.length → H s ≤ (R s).m)
    (hc : ∀ s, s.length = os.length → (R s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (R s).t + H s) :
    fair os.length (fun s => risk N (R s) (H s)) ≤
      (assignmentCount pay (os.count controlOnly) (os.count treatedOnly) (os.count both) : ℝ) /
        (1000 * (2:ℝ)^(os.count controlOnly+os.count treatedOnly+os.count both)) := by
  calc
    _ ≤ fair os.length (fun s =>
        (pay (observed false os s) (observed true os s) : ℝ) / 1000) := by
      apply fair_mono
      intro s hs
      exact (local_bound N (R s) (H s) (hh s hs)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast pay_mono (hc s hs) (ht s hs))
          (by norm_num))
    _ = _ := by
      simp only [div_eq_mul_inv, mul_comm _ (1000:ℝ)⁻¹]
      rw [fair_scale, fair_assignment]
      ring

/-- From 80 potential control defects to exactly 64 under treatment,
with no induced defects. The reduction is exactly 20%, inside the null. -/
theorem boundary_limit (N : ℕ) (os : List Potential)
    (hx : os.count controlOnly = 16) (hy : os.count treatedOnly = 0)
    (hz : os.count both = 64) (R : List Bool → Record) (H : List Bool → ℕ)
    (hh : ∀ s, s.length = os.length → H s ≤ (R s).m)
    (hc : ∀ s, s.length = os.length → (R s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (R s).t + H s) :
    fair os.length (fun s => risk N (R s) (H s)) ≤
      57053062776992120971094872 / 1208925819614629174706176000 := by
  apply (risk_le_assigned N os R H hh hc ht).trans_eq
  rw [hx, hy, hz, boundary_count]
  norm_num

/-- The same 80 defects would occur in both processes. -/
theorem unchanged_limit (N : ℕ) (os : List Potential)
    (hx : os.count controlOnly = 0) (hy : os.count treatedOnly = 0)
    (hz : os.count both = 80) (R : List Bool → Record) (H : List Bool → ℕ)
    (hh : ∀ s, s.length = os.length → H s ≤ (R s).m)
    (hc : ∀ s, s.length = os.length → (R s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (R s).t + H s) :
    fair os.length (fun s => risk N (R s) (H s)) ≤
      7055996535693821135974036 / 1208925819614629174706176000 := by
  apply (risk_le_assigned N os R H hh hc ht).trans_eq
  rw [hx, hy, hz, unchanged_count]
  norm_num

#print axioms boundary_count
#print axioms unchanged_count
#print axioms risk_le_assigned
#print axioms boundary_limit
#print axioms unchanged_limit
end TQM.BoundaryRisk
