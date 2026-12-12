import Evolution

/-! # Restarting the chart without the older readings

Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

noncomputable section
namespace EqualSmooth

variable {m : ℕ} (C : Chart m) (L : Law)

theorem pass_append (a h : Hist) (ha : m+1 ≤ a.length) :
    pass C (a++h) ↔ pass C a := by
  have hh : m+1 ≤ (a++h).length := by simp only [List.length_append]; omega
  simp only [pass, hh, ha, List.take_append_of_le_length ha, true_implies]

theorem run_forget (n : ℕ) (a h : Hist) (ha : m ≤ a.length) :
    run C L n (a++h) = run C L n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    unfold step
    congr 1
    funext x
    have hl : m+1 ≤ (x::a).length := by simp [ha]
    unfold reward
    rw [← List.cons_append, ih _ (by omega)]
    simp only [pass_append C _ h hl]

theorem run_drop (n : ℕ) (a h : Hist) : run C L n (a++h) ≤ run C L n a := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run_succ]
    apply L.mono (reward_test C (run_stable C L n) _) (reward_test C (run_stable C L n) _)
    intro x
    unfold reward
    rw [← List.cons_append]
    split
    next hp =>
      have hs : pass C (x::a) := fun hl => (pass_append C _ h hl).mp hp hl
      rw [if_pos hs]
      exact ih _
    · split
      · exact ((run_stable C L n).bound _).1
      · exact le_rfl

theorem run_bound (n : ℕ) (h : Hist) : run C L n h ≤ prob C L n :=
  run_drop C L n [] h

theorem prob_bound (n : ℕ) : prob C L n ∈ Set.Icc (0:ℝ) 1 :=
  (run_stable C L n).bound []

theorem prob_sub (i j : ℕ) : prob C L (i+j) ≤ prob C L i * prob C L j := by
  rw [mul_comm]
  unfold prob
  rw [run_add]
  exact walk_scale C L i (run_stable C L j) unit_stable (prob_bound C L j).1
    (fun h => by rw [mul_one]; exact run_bound C L j h) []

theorem run_init (hL : L.avg (fun _ => 1) = 1) (n : ℕ) (h : Hist)
    (hl : n + h.length ≤ m) : run C L n h = 1 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [run_succ]
    have hr : reward C (run C L n) h = fun _ => 1 := by
      funext x
      have hp : pass C (x::h) := by
        intro hw
        rw [List.length_cons] at hw
        omega
      unfold reward
      rw [if_pos hp, ih _ (by rw [List.length_cons]; omega)]
    rw [step, hr, hL]

end EqualSmooth
