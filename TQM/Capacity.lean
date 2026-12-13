import EndToEnd

/-! # Two guarantees with a hard cap on inspection effort
Stop at a prefix of the same frozen random order. Give no credit if
the checked rule has not passed by then. The argument even allows
the cutoff to vary from path to path.
Research direction by Hannan Shoukat. Formalization by OpenAI Codex. -/
namespace TQM.Capacity
open Final Program Stages

theorem prefix_pass (steps : List ℕ) (w : List Bool) (k : ℕ) :
    online steps (w.take k) = true → online steps w = true := by
  simp only [online, onlineFrom_iff, List.length_take]
  rintro ⟨i,hi,t,he,ht⟩
  rw [List.take_take, Nat.min_eq_left (le_min_iff.mp hi).1] at he
  exact ⟨i,(le_min_iff.mp hi).2,t,he,ht⟩

noncomputable def limited (l : Log) (cap : List Bool → ℕ) :=
  Permutation.prob l.labels (fun w => run 400 l.m l.c l.t (w.take (cap w)))

theorem limited_le (l : Log) (cap : List Bool → ℕ) :
    limited l cap ≤ approval 400 l := by
  rw [limited, approval, Permutation.uniform l.labels rfl, Permutation.uniform l.labels rfl]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  rw [Clean.accepted, Finset.mem_filter] at hw ⊢
  let steps := Release.schedule 400 (manifest l.m l.c l.t)
  exact ⟨hw.1,prefix_pass steps w (cap w) hw.2⟩

theorem both_limited (os : List Potential) (hn : os.length ≤ 400)
    (L : List Bool → Log) (cap : List Bool → List Bool → ℕ)
    (hc : ∀ s, s.length = os.length → (L s).c ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ (L s).t + hidden (L s)) :
    (Null 4 1 os → fair os.length (fun s => limited (L s) (cap s)) ≤ 1 / 20) ∧
    (∀ s, s.length = os.length →
      Power.pass (observed false os s) (observed true os s) = false →
      limited (L s) (cap s) ≤ 1 / 20) := by
  have h := both_guarantees os hn L hc ht
  constructor
  · intro h0
    exact le_trans (fair_mono _ _ _ (fun s _ => limited_le (L s) (cap s))) (h.1 h0)
  · intro s hs hf
    exact le_trans (limited_le _ _) (h.2 s hs hf)

#print axioms prefix_pass
#print axioms limited_le
#print axioms both_limited
end TQM.Capacity
