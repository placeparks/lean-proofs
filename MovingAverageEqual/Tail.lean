import Process

/-!
# Survival sums and disjoint two-step bounds

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The boundary term shrinks in probability units because any disjoint
pair of fresh draws has at most 120 admissible face pairs out of 400.
-/

namespace EqualProcess

/-- Numerator over 20^N of u(0) + u(1)/20 + ... + u(N)/20^N. -/
def tail (u : Nat → Nat) : Nat → Nat
  | 0 => u 0
  | n+1 => 20 * tail u n + u (n+1)

theorem restrictions (m n b : Nat) :
    o m n b ≤ q m n ∧ h m n b ≤ q m n := by
  induction n generalizing b with
  | zero => simp [o, h, q, paths]
  | succ n ih =>
    cases b with
    | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ b =>
      have old := ih b
      have forced : h m (n+1) (b+1) = h m n b := rfl
      rw [o_step, forced, q_step]
      constructor <;> omega

theorem next_le (m n : Nat) : q m (n+1) ≤ 20 * q m n := by
  have := restrictions m n m
  rw [q_step]
  omega

theorem words_le (m n : Nat) : q m n ≤ 20^n := by
  induction n with
  | zero => rw [zero_q]; exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ']
    exact Nat.le_trans (next_le m n) (Nat.mul_le_mul_left _ ih)

/-- The pair count splits into 20 possibilities starting with zero,
90 starting with one, and 10 starting with a high reading. -/
theorem pair_decay (m n : Nat) (hm : 1 ≤ m) :
    q m (n+2) ≤ 120 * q m n := by
  obtain ⟨b, rfl⟩ : ∃ b, m = b+1 := ⟨m-1, by omega⟩
  have prev := next_le (b+1) n
  have a := restrictions (b+1) n b
  have c := restrictions (b+1) n (b+1)
  have forced : h (b+1) (n+1) (b+1) = h (b+1) n b := rfl
  rw [q_step, o_step, forced]
  omega

theorem block_decay (m k n : Nat) (hm : 1 ≤ m) :
    q m (k+2*n) ≤ 120^n * q m k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans (pair_decay m (k+2*n) hm) (Nat.mul_le_mul_left _ ih)

#print axioms block_decay

end EqualProcess
