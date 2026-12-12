import Comparison
import Split
import Good

/-! # Uniform control of survival ratios, with unbounded noise

Only a suffix of length at most 4m+1 is replaced. The split inequality
bounds each replacement relative to survival at the original horizon.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/
noncomputable section
namespace EqualSmooth

variable {m : ℕ} (C : Chart m) {L G : Law} {e p : ℝ} (ct : Control m L G e p)
  (hm : 2 ≤ m)

def survival (L : Law) (n : ℕ) := prob C L (m+n)

include ct hm

theorem ref_upper :
    prob C L (2*m+1) ≤ (v m + eta m e) * prob C L (2*m) := by
  have hl := hybrid_loss C ct (prob_split C ct) 0 (2*m+1)
  simp only [zero_add, hybrid, walk] at hl
  have ha := prob_anti C L (show 2*m ≤ 2*m+1 by omega)
  have hg := (good_ref C ct hm).trans (mul_le_mul_of_nonneg_left
    (run_good_le C ct (2*m) []) (v_pos m hm).le)
  have hc := cost_le ct (2*m+1) (by omega)
  have hd := mul_le_mul_of_nonneg_left ha (cost_nonneg ct (2*m+1))
  have hb := mul_le_mul_of_nonneg_right (show cost m (2*m+1) e ≤ eta m e by
    linarith only [hc, ct.ep]) (prob_bound C L (2*m)).1
  unfold prob at *
  linarith only [hl, hg, hd, hb]

private theorem transfer (i t : ℕ) (ht : t ≤ 4*m+1)
    (hg : u m * (1-e) * hybrid C L G i t ≤ hybrid C L G i (t+1)) :
    (u m - eta m e) * prob C L (i+t) ≤ prob C L (i+t+1) := by
  have hl := hybrid_loss C ct (prob_split C ct) i t
  have hnext := hybrid_le C ct i (t+1)
  rw [← Nat.add_assoc] at hnext
  have hu := u_pos m hm
  have hw : u m * (1-e) ≤ 1 := by
    nlinarith only [u_le m hm, mul_nonneg hu.le ct.ep]
  have ha := mul_le_mul_of_nonneg_left hl (mul_nonneg hu.le (sub_nonneg.mpr ct.el.le))
  have hb := mul_le_mul_of_nonneg_right hw (mul_nonneg (cost_nonneg ct t)
    (prob_bound C L (i+t)).1)
  have hc := mul_le_mul_of_nonneg_right (cost_le ct t ht) (prob_bound C L (i+t)).1
  have hd := mul_le_mul_of_nonneg_right (u_le m hm)
    (mul_nonneg ct.ep (prob_bound C L (i+t)).1)
  linarith only [hg, ha, hb, hc, hd, hnext]

theorem later_lower (N : ℕ) (hN : 2*m+1 ≤ N) :
    (u m - eta m e) * prob C L N ≤ prob C L (N+1) := by
  by_cases ht : N ≤ 4*m+1
  · simpa only [zero_add] using transfer C ct hm 0 N ht (good_short C ct hm N hN)
  · have hu := mul_nonneg (u_pos m hm).le (sub_nonneg.mpr ct.el.le)
    let i := N-(4*m+1)
    have hh := walk_lower C L i (run_stable C G (4*m+1)) (run_stable C G (4*m+1+1))
      hu (good_long C ct hm) []
    have he : i+(4*m+1) = N := by unfold i; omega
    simpa only [he] using transfer C ct hm i (4*m+1) le_rfl hh

variable (he : eta m e ≤ delta m / 4)
include he

theorem reference_drop : survival C L (m+1) < survival C L m := by
  have hv : v m + eta m e < 1 := by linarith [gap m hm, delta_pos m hm, u_le m hm]
  unfold survival
  rw [show m+(m+1) = 2*m+1 by omega, show m+m = 2*m by omega]
  exact (ref_upper C ct hm).trans_lt (mul_lt_of_lt_one_left (prob_pos C ct _) hv)

/-- The gap survives at every index, including the first one after the reference. -/
theorem reversed_ratio (n : ℕ) (hn : m+1 ≤ n) :
    survival C L (m+1) / survival C L m + delta m / 2 <
    survival C L (n+1) / survival C L n := by
  have hr : survival C L (m+1) / survival C L m ≤ v m + eta m e := by
    apply (div_le_iff₀ (prob_pos C ct _)).mpr
    unfold survival
    rw [show m+(m+1) = 2*m+1 by omega, show m+m = 2*m by omega]
    exact ref_upper C ct hm
  have hl : u m - eta m e ≤ survival C L (n+1) / survival C L n := by
    apply (le_div_iff₀ (prob_pos C ct _)).mpr
    exact later_lower C ct hm (m+n) (by omega)
  linarith only [he, gap m hm, hr, hl]

#print axioms reversed_ratio
end EqualSmooth
