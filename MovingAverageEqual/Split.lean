import Forget

/-!
# Joining two survival blocks

The first block only needs low readings among its final `m` entries. A further
low reading connects it to the second block, whose first `m` readings can then
erase that history. The one-step lower bound is used at most `2*m+1` times.

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

noncomputable section
namespace EqualSmooth

variable {m : ℕ} (C : Chart m) {L G : Law} {e p : ℝ} (ct : Control m L G e p)

private def Low (m k : ℕ) (h : Hist) : Prop :=
  ∀ x ∈ h.take k, x ≤ 1 + tol m

private theorem Low.cons {k : ℕ} {h : Hist} {x : ℝ}
    (hh : Low m k h) (hx : x ≤ 1 + tol m) : Low m (k+1) (x :: h) := by
  intro y hy
  rw [List.take_succ_cons, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact hh y hy

private theorem Low.next {h : Hist} {x : ℝ}
    (hh : Low m m h) (hx : x ≤ 1 + tol m) : Low m m (x :: h) :=
  fun y hy => hh.cons hx y (List.take_subset_take_left _ (Nat.le_succ m) hy)

include ct

/-- Reading low values until the old history has disappeared costs at most
one factor of p for each missing entry of the new history. -/
private theorem join_start (j : ℕ) (a h : Hist) (hh : Low m m (a ++ h)) :
    p^(m-a.length) * run C L j a ≤ run C L j (a ++ h) := by
  induction j generalizing a with
  | zero =>
    change p^(m-a.length) * 1 ≤ 1
    rw [mul_one]
    exact pow_le_one₀ ct.pl.le ct.pu
  | succ j ih =>
    by_cases ha : m ≤ a.length
    · rw [run_forget C L _ a h ha, Nat.sub_eq_zero_of_le ha, pow_zero, one_mul]
    rw [show m-a.length = m-(a.length+1)+1 by omega, pow_succ', run_succ]
    apply ct.low (reward_test C (run_stable C L j) (a ++ h))
      (reward_test C (run_stable C L j) a) (pow_nonneg ct.pl.le _)
    intro x hx
    unfold reward
    rw [if_pos (pass_low C _ (hh.cons hx))]
    split
    · exact ih (x :: a) (hh.next hx)
    · rw [mul_zero]
      exact ((run_stable C L j).bound _).1

/-- Extend a surviving block by a continuation whose survival is uniformly
bounded below on histories with low final readings. -/
private theorem join_end (n t : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (tail : ∀ g, Low m m g → b ≤ run C L t g)
    (h : Hist) (hh : Low m (m-n) h) :
    p^(min n m) * b * run C L n h ≤ run C L (n+t) h := by
  induction n generalizing h with
  | zero =>
    rw [zero_add, Nat.zero_min, pow_zero, one_mul]
    change b * 1 ≤ _
    rw [mul_one]
    exact tail h hh
  | succ n ih =>
    have hc := mul_nonneg (pow_nonneg ct.pl.le n) hb
    rw [Nat.succ_add]
    by_cases hn : m ≤ n
    · rw [Nat.min_eq_right (by omega : m ≤ n+1)]
      have all (g : Hist) : p^m * b * run C L n g ≤ run C L (n+t) g := by
        simpa only [Nat.min_eq_right hn] using
          ih g (by simp [Low, Nat.sub_eq_zero_of_le hn])
      exact walk_lower C L 1 (run_stable C L n) (run_stable C L (n+t))
        (mul_nonneg (pow_nonneg ct.pl.le _) hb) all h
    rw [Nat.min_eq_left (by omega : n+1 ≤ m), pow_succ', mul_assoc p, run_succ, run_succ]
    apply ct.low (reward_test C (run_stable C L (n+t)) h)
      (reward_test C (run_stable C L n) h) hc
    intro x hx
    unfold reward
    split
    · have hg : Low m (m-n) (x::h) := by
        rw [show m-n = m-(n+1)+1 by omega]
        exact hh.cons hx
      simpa only [Nat.min_eq_left (by omega : n ≤ m)] using ih (x::h) hg
    · rw [mul_zero]

private theorem join_middle (j : ℕ) (h : Hist) (hh : Low m m h) :
    p * (p^m * prob C L j) ≤ run C L (j+1) h := by
  have hu : Test (fun _ => (1:ℝ)) :=
    ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => le_rfl⟩
  have hc := mul_nonneg (pow_nonneg ct.pl.le m) ((run_stable C L j).bound []).1
  have hl := ct.low (reward_test C (run_stable C L j) h) hu hc (by
    intro x hx
    rw [mul_one, reward, if_pos (pass_low C _ (hh.cons hx))]
    exact join_start C ct j [] (x::h) (hh.next hx))
  rw [ct.prob, mul_one] at hl
  exact hl

theorem prob_split (i j : ℕ) :
    prob C L i * prob C L j ≤ 2^(2*(m+1)) * prob C L (i+1+j) := by
  have hi : 0 ≤ prob C L i := ((run_stable C L i).bound []).1
  have hj : 0 ≤ prob C L j := ((run_stable C L j).bound []).1
  have hb := mul_nonneg ct.pl.le (mul_nonneg (pow_nonneg ct.pl.le m) hj)
  have h := join_end C ct i (j+1) hb (join_middle C ct j) [] (by simp [Low])
  have ht : p^(2*m+1) * (prob C L i * prob C L j) ≤ prob C L (i+1+j) := by
    rw [show i+1+j = i+(j+1) by omega]
    apply le_trans _ h
    have hw := pow_le_pow_of_le_one ct.pl.le ct.pu
      (by omega : min i m + (m+1) ≤ 2*m+1)
    apply (mul_le_mul_of_nonneg_right hw (mul_nonneg hi hj)).trans
    rw [pow_add, pow_succ]
    unfold prob
    exact le_of_eq (by ring)
  calc
    _ = 1 * (prob C L i * prob C L j) := by rw [one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ct.pow (mul_nonneg hi hj)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem prob_pos (n : ℕ) : 0 < prob C L n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    have h := prob_split C ct n 0
    change prob C L n * 1 ≤ 2^(2*(m+1)) * prob C L (n+1) at h
    rw [mul_one] at h
    exact pos_of_mul_pos_right (ih.trans_le h) (by positivity)

end EqualSmooth
