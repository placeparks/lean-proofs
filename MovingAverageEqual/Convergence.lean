import Survival

/-!
# An explicit Cauchy bound and the first alarm distribution for every span

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

At index n all numerators share denominator 20^(m+n). The count of
passing extensions by two positions is at most 120 times the old count,
so p_(n+2) ≤ (3/10) p_n. This gives a uniform bound of 2 p_n for
the sum of any number of future survival probabilities after n.
We also bound the censored term (n+1) p_n, proving that the first
moment and the survival sum have the same limit in rational arithmetic.
-/
namespace EqualProcess

theorem surv_step (m n : Nat) (hm : 2 ≤ m) :
    surv m (n+1) ≤ 20 * surv m n := by
  rw [surv_eq m (n+1) hm (by omega), ← Nat.add_assoc]
  apply Nat.le_trans (next_le m (m+n))
  apply Nat.mul_le_mul_left
  cases n with
  | zero => rw [surv_zero, Nat.add_zero]; exact words_le m m
  | succ n => rw [surv_eq m (n+1) hm (by omega)]; exact Nat.le_refl _

theorem surv_pair (m n : Nat) (hm : 2 ≤ m) :
    surv m (n+2) ≤ 120 * surv m n := by
  rw [surv_eq m (n+2) hm (by omega), ← Nat.add_assoc]
  apply Nat.le_trans (pair_decay m (m+n) (by omega))
  apply Nat.mul_le_mul_left
  cases n with
  | zero => rw [surv_zero, Nat.add_zero]; exact words_le m m
  | succ n => rw [surv_eq m (n+1) hm (by omega)]; exact Nat.le_refl _

/-- The numerator of the probability of first failure at window n+1.
The inequality surv_step ensures that subtraction is exact. -/
def alarm (m n : Nat) := 20 * surv m n - surv m (n+1)

def mass (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 20 * mass m n + alarm m n

def moment (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 20 * moment m n + (n+1) * alarm m n

theorem split_alarm (m n : Nat) (hm : 2 ≤ m) :
    alarm m n + surv m (n+1) = 20 * surv m n :=
  Nat.sub_add_cancel (surv_step m n hm)

theorem mass_balance (m n : Nat) (hm : 2 ≤ m) :
    mass m n + surv m n = 20^(m+n) := by
  induction n with
  | zero => simp [mass, surv_zero]
  | succ n ih =>
    rw [mass, Nat.add_assoc, split_alarm m n hm, ← Nat.mul_add, ih,
      ← Nat.add_assoc, Nat.pow_succ']

/-- The finite tail-sum formula retains the contribution of paths
that have survived through n windows. -/
theorem tail_identity (m n : Nat) (hm : 2 ≤ m) :
    tail (surv m) n = moment m n + (n+1) * surv m n := by
  induction n with
  | zero => simp [tail, moment]
  | succ n ih =>
    rw [tail, ih, Nat.mul_add, moment, Nat.succ_mul (n+1), Nat.add_assoc,
      Nat.add_assoc, ← Nat.add_assoc ((n+1) * _), ← Nat.mul_add,
      split_alarm m n hm, Nat.mul_left_comm (n+1) 20]

theorem moment_mono (m n j : Nat) : 20^j * moment m n ≤ moment m (n+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, moment, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

theorem tail_mono (m n j : Nat) :
    20^j * tail (surv m) n ≤ tail (surv m) (n+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, tail, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

/-- A uniform bound on survival probabilities. The offset 3 allows
the quadratic multiplier to grow more slowly than the two-step decay. -/
theorem surv_quadratic (m n : Nat) (hm : 2 ≤ m) :
    (n+3) * (n+3) * surv m n ≤ 16 * 20^(m+n) := by
  match n with
  | 0 => rw [surv_zero, Nat.add_zero]; exact Nat.mul_le_mul_right _ (by decide)
  | 1 =>
    have h := surv_step m 0 hm
    rw [surv_zero] at h
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left 16 h
  | n+2 =>
    have factor : (n+2+3) * (n+2+3) * 120 ≤ 400 * ((n+3) * (n+3)) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    calc
      _ ≤ (n+2+3) * (n+2+3) * (120 * surv m n) :=
        Nat.mul_le_mul_left _ (surv_pair m n hm)
      _ = (n+2+3) * (n+2+3) * 120 * surv m n := by ac_rfl
      _ ≤ 400 * ((n+3) * (n+3)) * surv m n := Nat.mul_le_mul_right _ factor
      _ = 400 * ((n+3) * (n+3) * surv m n) := Nat.mul_assoc _ _ _
      _ ≤ 400 * (16 * 20^(m+n)) := Nat.mul_le_mul_left 400 (surv_quadratic m n hm)
      _ = _ := by
        rw [← Nat.add_assoc, Nat.pow_add 20 (m+n), show (20 : Nat)^2 = 400 from rfl]
        ac_rfl

theorem moment_bound (m n r : Nat) (hm : 2 ≤ m) (hn : 17*r ≤ n) :
    r * ((n+3) * surv m n) < 20^(m+n) := by
  have h : 17 * (r * ((n+3) * surv m n)) ≤ 16 * 20^(m+n) := by
    rw [← Nat.mul_assoc 17 r]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 17*r ≤ n+3))
    rw [← Nat.mul_assoc]
    exact surv_quadratic m n hm
  have hp : 0 < (20 : Nat)^(m+n) := Nat.pow_pos (by decide)
  omega

/-- No probability is lost at an infinite waiting time. -/
theorem normalized (m : Nat) (hm : 2 ≤ m) :
    ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N,
      mass m n ≤ 20^(m+n) ∧ r * (20^(m+n) - mass m n) < 20^(m+n) := by
  refine fun r _ => ⟨17*r, ?_⟩
  intro n hn
  rw [← mass_balance m n hm, Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [mass_balance m n hm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
    (by omega : 0 < n+3))) (moment_bound m n r hm hn)

theorem moment_equiv (m : Nat) (hm : 2 ≤ m) :
    ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N,
      r * (tail (surv m) n - moment m n) < 20^(m+n) := by
  refine fun r _ => ⟨17*r, ?_⟩
  intro n hn
  rw [tail_identity m n hm, Nat.add_sub_cancel_left]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (by omega : n+1 ≤ n+3))) (moment_bound m n r hm hn)

/-- The residual sum after n is bounded by twice the current survival
probability, regardless of how many more terms we include. -/
theorem tail_upper (m n j : Nat) (hm : 2 ≤ m) :
    tail (surv m) (n+j) ≤ 20^j * (tail (surv m) n + 2 * surv m n) := by
  match j with
  | 0 => simp
  | 1 =>
    have := surv_step m n hm
    rw [tail, Nat.pow_one]
    omega
  | j+2 =>
    have h1 := surv_step m n hm
    have h2 := surv_pair m n hm
    have h3 : tail (surv m) (n+2) + 2 * surv m (n+2) ≤
        400 * (tail (surv m) n + 2 * surv m n) := by
      rw [tail, tail, Nat.add_assoc n 1 1, show (1:Nat)+1 = 2 from rfl]
      omega
    rw [show n+(j+2) = n+2+j by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (tail_upper m (n+2) j hm) (Nat.mul_le_mul_left _ h3)

private theorem increment (f : Nat → Nat) (m n j r : Nat) (hm : 2 ≤ m) (hn : 17*r ≤ n)
    (h : f (n+j) ≤ 20^j * (f n + (n+3) * surv m n)) :
    r * (f (n+j) - 20^j * f n) < 20^(m+(n+j)) := by
  rw [Nat.mul_add] at h
  calc
    _ ≤ r * (20^j * ((n+3) * surv m n)) := Nat.mul_le_mul_left _ (by omega)
    _ = (r * ((n+3) * surv m n)) * 20^j := by ac_rfl
    _ < 20^(m+n) * 20^j := Nat.mul_lt_mul_of_pos_right
      (moment_bound m n r hm hn) (Nat.pow_pos (by decide))
    _ = _ := by rw [← Nat.pow_add, Nat.add_assoc]

/-- Cauchy criterion for the survival sum, with modulus N = 17r. -/
theorem cauchy (m : Nat) (hm : 2 ≤ m) :
    ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N, ∀ j,
      r * (tail (surv m) (n+j) - 20^j * tail (surv m) n) < 20^(m+(n+j)) := by
  refine fun r _ => ⟨17*r, ?_⟩
  intro n hn j
  apply increment (tail (surv m)) m n j r hm hn
  exact Nat.le_trans (tail_upper m n j hm) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 2 ≤ n+3)) _))

/-- Cauchy criterion for the actual first-alarm moment, with the same modulus. -/
theorem moment_cauchy (m : Nat) (hm : 2 ≤ m) :
    ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N, ∀ j,
      r * (moment m (n+j) - 20^j * moment m n) < 20^(m+(n+j)) := by
  refine fun r _ => ⟨17*r, ?_⟩
  intro n hn j
  apply increment (moment m) m n j r hm hn
  have h := tail_upper m n j hm
  rw [tail_identity m (n+j) hm, tail_identity m n hm, Nat.add_assoc (moment m n),
    ← Nat.add_mul] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

#print axioms normalized
#print axioms tail_identity
#print axioms moment_equiv
#print axioms cauchy
#print axioms moment_cauchy
end EqualProcess
