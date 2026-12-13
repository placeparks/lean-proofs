import Stages
import Evidence

/-! # From a checked schedule to a conditional risk

The sample space is the uniform binary order of a fixed manifest with h
hidden defects. Every word has probability 1 / choose(m,h). An empty
schedule always withholds credit.

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.
-/
namespace TQM.Audit

noncomputable def risk (steps : List ℕ) (m h : ℕ) : ℝ :=
  ((Clean.accepted m h (Stages.hit steps)).card : ℝ) / (m.choose h : ℝ)

theorem risk_le (steps : List ℕ) (m h : ℕ) (hh : h ≤ m) (budget : ℕ → ℕ)
    (hb : Stages.fits steps m budget = true) (a b : ℕ) (hpos : 0 < b)
    (hcap : budget h * b ≤ (m.choose h) * a) : risk steps m h ≤ (a : ℝ) / b := by
  have hB := (Stages.fits_iff steps m budget).mp hb h hh
  have hL := (Nat.mul_le_mul_right b hB).trans hcap
  have hc : 0 < (m.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hh
  apply (div_le_div_iff₀ hc (by exact_mod_cast hpos)).mpr
  rw [mul_comm (a:ℝ)]
  exact_mod_cast hL

theorem risk_nil (m h : ℕ) : risk [] m h = 0 := by
  simp [risk, Clean.accepted, Stages.hit]

#print axioms risk_le
end TQM.Audit
