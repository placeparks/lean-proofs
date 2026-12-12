import Process

/-!
# Exact face counts through the reference comparison

Hannan Shoukat · Formalization by OpenAI Codex.

At most two high labels can occur in the first 2m+1 positions.
The formulas here follow directly from the backward counting equations.
All identities are for face counts before division by powers of 20.
In particular the reference loss is 10 q(2m) - q(2m+1).
-/

namespace EqualProcess

theorem tri_mono {a b : Nat} (hab : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · subst a
      exact Nat.le_refl _
    · have := ih (by omega)
      rw [tri]
      omega

theorem tri_double (m : Nat) (hm : 2 ≤ m) : m ≤ 2 * tri m := by
  cases m with
  | zero => omega
  | succ n => rw [tri]; omega

/-- When the initial prohibition covers all the draws, each draw
has exactly ten ordinary possibilities. -/
theorem ordinary_short (m n b : Nat) (hn : n ≤ b) (hb : b ≤ m) :
    o m n b = 10^n := by
  induction n generalizing b with
  | zero => rw [zero_o, Nat.pow_zero]
  | succ n ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [o_step, ih b (by omega) (by omega), ih m (by omega) (by omega),
        Nat.pow_succ]
      omega

/-- All ordinary words, or one high draw with every other draw zero. -/
theorem q_short (m n : Nat) (hn : n ≤ m+1) :
    q m n = 10^n + 10*n := by
  induction n with
  | zero => rw [zero_q]
  | succ n ih =>
    rw [q_step, ih (by omega), ordinary_short m n m (by omega) (by omega),
      high_short m n m (by omega), Nat.pow_succ]
    omega

theorem loss_m (m : Nat) (_hm : 2 ≤ m) :
    10 * q m m + 10 = q m (m+1) + 90*m := by
  rw [q_short m m (by omega), q_short m (m+1) (by omega), Nat.pow_succ]
  omega

/-- The factor nine clears the denominator in the geometric sum. -/
theorem ordinary_middle (m i : Nat) (hi : i ≤ m+1) :
    9 * o m (m+i) m + 10 = 9 * 10^(m+i) + 10 * 10^i := by
  induction i with
  | zero =>
    rw [Nat.add_zero m, ordinary_short m m m (by omega) (by omega), Nat.pow_zero]
  | succ i ih =>
    have prev := ih (by omega)
    rw [← Nat.add_assoc, o_delta, high_short m i m (by omega),
      Nat.pow_succ, Nat.pow_succ]
    omega

/-- At length m+i, the two-high contribution is 100 times tri i.
This formula also covers i=0 and i=1, where that term vanishes. -/
theorem q_middle (m i : Nat) (hi : i ≤ m+1) :
    9 * q m (m+i) + 90*i + 20 =
      9 * 10^(m+i) + 90*m + 20 * 10^i + 900 * tri i := by
  induction i with
  | zero =>
    rw [Nat.add_zero m, q_short m m (by omega), Nat.pow_zero, tri]
    omega
  | succ i ih =>
    have prev := ih (by omega)
    have ord := ordinary_middle m i (by omega)
    rw [← Nat.add_assoc, q_step, high_long m i m, q_short m i (by omega),
      Nat.pow_succ, Nat.pow_succ, tri]
    omega

theorem loss_early (m i : Nat) (hi : i ≤ m) :
    10 * q m (m+i) + 190 * i + 10 =
      q m (m+i+1) + 90 * m + 900 * tri i := by
  have a := q_middle m i (by omega)
  have b := ordinary_middle m i (by omega)
  rw [q_step, high_long m i m, q_short m i (by omega)]
  omega

theorem loss_ref (m : Nat) (_hm : 2 ≤ m) :
    10 * q m (2*m) + 100 * tri (m+1) + 10 =
      q m (2*m+1) + 1000 * tri m := by
  rw [show 2*m = m+m by omega, tri]
  have := loss_early m m (by omega)
  omega

theorem loss_short (m n : Nat) (hm : 2 ≤ m) (hn : m ≤ n) (hn' : n ≤ 2*m) :
    10 * q m n ≤ q m (n+1) + 1000 * tri m := by
  by_cases e : n = m
  · subst n
    have := loss_m m hm
    have := tri_double m hm
    omega
  · have eq := loss_early m (n-m) (by omega)
    rw [show m+(n-m) = n by omega] at eq
    have htri := tri_mono (a := n-m) (b := m) (by omega)
    have hmtri : m ≤ tri m + 1 := by
      cases m with
      | zero => omega
      | succ r => rw [tri]; omega
    omega

private theorem growth (m : Nat) (hm : 2 ≤ m) :
    600 * 10^m + 27000 * tri m ≤ 9 * 10^(2*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 1
    · subst m
      decide
    · have prev := ih (by omega)
      have size := tri_double m (by omega)
      rw [show 2*(m+1) = 2*m+1+1 by omega, tri, Nat.pow_succ,
        Nat.pow_succ, Nat.pow_succ]
      omega

theorem upper_ref (m : Nat) (hm : 2 ≤ m) :
    30 * q m (2*m) ≤ 31 * 10^(2*m) := by
  have a := q_middle m m (by omega)
  rw [show m+m = 2*m by omega] at a
  have b := growth m hm
  omega

#print axioms loss_m
#print axioms loss_ref
#print axioms loss_short
#print axioms upper_ref

end EqualProcess
