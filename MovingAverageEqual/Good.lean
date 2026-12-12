import Evolution
import Constants

/-! # All-good stretches of the perturbed process

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Common bounded noise and perturbed weights leave all the integer pass
decisions unchanged. After m good draws this applies even if the chart
started with an arbitrary real history. All bounds compare unnormalized
probabilities, so a history with no surviving continuations is allowed.
-/

noncomputable section
namespace EqualSmooth
open EqualProcess

variable {m : ℕ} {L G : Law} {e p : ℝ}

def Near (m : ℕ) (xs : Hist) (ys : List ℕ) : Prop :=
  List.Forall₂ (fun x (y:ℕ) => |x - (y:ℝ)| ≤ tol m) (xs.take m) (ys.take m)

private theorem near_cons {xs : Hist} {ys : List ℕ} (h : Near m xs ys)
    (a : ℕ) (z : ℝ) (hz : |z| ≤ tol m) : Near m (((a:ℝ)+z)::xs) (a::ys) := by
  have g : List.Forall₂ (fun x (y:ℕ) => |x - (y:ℝ)| ≤ tol m)
      (((a:ℝ)+z)::xs.take m) (a::ys.take m) := .cons (by simpa using hz) h
  rw [← List.take_succ_cons, ← List.take_succ_cons] at g
  simpa only [Near, List.take_take, Nat.min_eq_left (Nat.le_succ m)] using
    List.forall₂_take m g

variable (C : Chart m) (ct : Control m L G e p) (hm : 2 ≤ m)
include ct hm

/-- Exact comparison to the integer weighted word count. -/
theorem run_count (n : ℕ) (xs : Hist) (ys : List ℕ) (h : Near m xs ys) :
    run C G n xs = ((1-e)/20)^n * (follow m n ys : ℝ) := by
  induction n generalizing xs ys with
  | zero => simp [run, walk, follow]
  | succ n ih =>
    let branch (a : ℕ) := if ok m a ys then follow m n (a::ys) else 0
    let amount (a : ℕ) := ((1-e)/20)^n * (branch a : ℝ)
    have one (a : ℕ) (z : ℝ) (hz : |z| ≤ tol m) :
        reward C (run C G n) xs ((a:ℝ)+z) = amount a := by
      unfold reward amount branch
      have hd := pass_discrete C hm xs ys a z hz h
      simp only [hd]
      split
      · exact ih _ _ (near_cons h a z hz)
      · simp
    rw [run_succ, step, ct.exactGood (reward_test C (run_stable C G n) xs)
      (amount 0) (amount 1) (amount (m+2)) (by simpa using one 0)
        (by simpa using one 1) (by simpa using one (m+2))]
    change _ = ((1-e)/20)^(n+1) * ((branch 0 + 9 * branch 1 + 10 * branch (m+2) : ℕ) : ℝ)
    unfold amount
    push_cast
    rw [pow_succ]
    ring

theorem run_empty (n : ℕ) (hn : m+1 ≤ n) :
    run C G n [] = ((1-e)/20)^n * (q m n : ℝ) := by
  rw [run_count C ct hm n [] [] (by simp [Near]), start_count m n hm hn]

omit hm in
private theorem scale_lower (n : ℕ) (a b : ℝ) (h : 20 * u m * a ≤ b) :
    u m * (1-e) * (((1-e)/20)^n * a) ≤ ((1-e)/20)^(n+1) * b := by
  have hw : 0 ≤ (1-e)/20 := div_nonneg (sub_nonneg.mpr ct.el.le) (by norm_num)
  calc
    _ = ((1-e)/20)^(n+1) * (20 * u m * a) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hw _)

theorem good_short (n : ℕ) (hn : 2*m+1 ≤ n) :
    u m * (1-e) * run C G n [] ≤ run C G (n+1) [] := by
  rw [run_empty C ct hm n (by omega), run_empty C ct hm (n+1) (by omega)]
  exact scale_lower ct n _ _ (short_real m n hm hn)

theorem good_ref : run C G (2*m+1) [] ≤ v m * run C G (2*m) [] := by
  rw [run_empty C ct hm (2*m+1) (by omega), run_empty C ct hm (2*m) (by omega)]
  have hw : 0 ≤ (1-e)/20 := div_nonneg (sub_nonneg.mpr ct.el.le) (by norm_num)
  have hv := v_pos m hm
  calc
    _ ≤ ((1-e)/20)^(2*m+1) * (20 * v m * q m (2*m)) :=
      mul_le_mul_of_nonneg_left (ref_real m hm).le (pow_nonneg hw _)
    _ = (1-e) * (v m * (((1-e)/20)^(2*m) * q m (2*m))) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (sub_le_self _ ct.ep)

/-- First fill the memory with m good readings, then compare the
remaining suffix to the count from its remembered discrete labels. -/
theorem good_long (h : Hist) :
    u m * (1-e) * run C G (4*m+1) h ≤ run C G (4*m+1+1) h := by
  have flush (t : ℕ) (xs : Hist) (ys : List ℕ) (hl : m ≤ xs.length + t)
      (hn : List.Forall₂ (fun x (y:ℕ) => |x - (y:ℝ)| ≤ tol m) xs ys)
      (ha : alphabet m ys) :
      u m * (1-e) * run C G (3*m+1+t) (xs ++ h) ≤ run C G (3*m+1+t+1) (xs ++ h) := by
    induction t generalizing xs ys with
    | zero =>
      have near : Near m (xs ++ h) ys := by
        unfold Near
        rw [List.take_append_of_le_length (show m ≤ xs.length by omega)]
        exact List.forall₂_take m hn
      rw [run_count C ct hm _ _ _ near, run_count C ct hm _ _ _ near]
      exact scale_lower ct _ _ _ (long_real m (3*m+1) ys hm le_rfl ha)
    | succ t ih =>
      apply ct.goodLower (reward_test C (run_stable C G (3*m+1+t+1)) (xs ++ h))
        (reward_test C (run_stable C G (3*m+1+t)) (xs ++ h))
        (mul_nonneg (u_pos m hm).le (sub_nonneg.mpr ct.el.le))
      intro a z aa hz
      unfold reward
      split
      · exact ih (((a:ℝ)+z)::xs) (a::ys) (by simp only [List.length_cons]; omega)
          (.cons (by simpa using hz) hn) (List.forall_mem_cons.mpr ⟨aa, ha⟩)
      · simp
  rw [show 4*m+1 = 3*m+1+m by omega]
  exact flush m [] [] (by simp) .nil (by simp [alphabet])

#print axioms run_count
#print axioms good_short
#print axioms good_ref
#print axioms good_long

end EqualSmooth
