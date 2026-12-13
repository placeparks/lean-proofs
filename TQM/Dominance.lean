import Power

/-! # Full-data dominance over the original product rule

Research direction by Hannan Shoukat. Formalization by OpenAI Codex.

This implication concerns the two complete-data screens only. It does
not compare inspection effort or the probability of a favorable audit
under incomplete reporting.
-/

namespace TQM.Power

private theorem baseline_line (c t : ℕ) (h : baseline c t = true) :
    8*t+60 < 5*c := by
  let g : ℝ := 2*(103/100:ℝ)^4-1
  let r : ℝ := 1+2*(1/(103/100:ℝ)-(103/100:ℝ)^4)
  have hg : 1 ≤ g := by norm_num [g]
  have hr : 0 ≤ r := by norm_num [r]
  have hgr : g^8*r^5 ≤ 1 := by norm_num [g,r]
  have h12 : (g^12)^5 < 20^5 := by norm_num [g]
  have hv : (20:ℝ) ≤ g^c*r^t := (baseline_iff c t).mp h
  by_contra! hn
  have impossible : (20:ℝ)^5 < 20^5 := by
    calc
      (20:ℝ)^5 ≤ (g^c*r^t)^5 := pow_le_pow_left₀ (by norm_num) hv _
      _ = g^(5*c)*r^(5*t) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm c 5, Nat.mul_comm t 5]
      _ ≤ g^(8*t+60)*r^(5*t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hn) (pow_nonneg hr _)
      _ = (g^8*r^5)^t*(g^12)^5 := by
        rw [pow_add, pow_mul, pow_mul, mul_pow]
        ring
      _ ≤ (g^12)^5 := mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) hgr)
      _ < 20^5 := h12
  exact (lt_irrefl _ impossible)

theorem dominance (c t : ℕ) (h : baseline c t = true) : pass c t = true := by
  rw [pass, decide_eq_true_eq]
  have hl := baseline_line c t h
  let v := 5*c - (8*t+60)
  have hv : 5*c = v+8*t+60 := by unfold v; omega
  have hd : 5*(4*c-5*t) = 4*v+7*t+240 := by omega
  have hs := congrArg (fun n : ℕ => n^2) hd
  have ht : t ≤ t^2 := Nat.le_self_pow (by decide) t
  nlinarith only [hv, hs, ht, Nat.zero_le t, Nat.zero_le v,
    Nat.zero_le (v*t), Nat.zero_le (v^2)]

theorem fair_dominance (os : List Potential) :
    fair os.length (fun s =>
      ((baseline (observed false os s) (observed true os s)).toNat : ℝ)) ≤
    fair os.length (fun s =>
      ((pass (observed false os s) (observed true os s)).toNat : ℝ)) := by
  apply fair_mono
  intro s _
  cases h : baseline (observed false os s) (observed true os s) with
  | true => rw [dominance _ _ h]
  | false => simp

#print axioms dominance
#print axioms fair_dominance
end TQM.Power
