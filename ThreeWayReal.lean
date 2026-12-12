import ThreeWay

/- Positive reals via nested binary intervals. At precision m an item is
   in [d/2^m,(d+1)/2^m]. Either binary expansion of a dyadic is allowed.
   Strict comparison of two block sums or spreads means their difference
   in units of 2^(-m) eventually exceeds every fixed error budget.
   See ThreeWay.md for the interpretation of these definitions. -/
namespace ThreeWay

abbrev Digits := Nat → Input

def realOrdered (x : Digits) (n : Nat) : Prop :=
  (∀ m i, 1 ≤ i → i ≤ n →
    x (m+1) i = 2*x m i ∨ x (m+1) i = 2*x m i + 1) ∧
  (∀ m i, 1 ≤ i → i < n → x m (i+1) ≤ x m i) ∧
  (∃ M, ∀ m, M ≤ m → ∀ i, 1 ≤ i → i ≤ n → 0 < x m i)

def strict (a b : Input → Nat) (x : Digits) : Prop :=
  ∀ B : Nat, ∃ M, ∀ m, M ≤ m → a (x m) + B < b (x m)

def realRev (p : Word) (i j : Letter) :=
  ∃ x, realOrdered x p.length ∧ strict (fun u => total u i p) (fun u => total u j p) x

def realCounterexample (n : Nat) :=
  ∃ p q : Word, p.length = n ∧ q.length = n ∧ valid p = true ∧ valid q = true ∧
    p ≠ q ∧ realRev p 0 1 ∧ realRev p 0 2 ∧ realRev p 1 2 ∧
    ∀ x, realOrdered x n → ¬ strict (J p) (J q) x

def embed (u : Input) : Digits := fun m i => 2^m * u i

theorem embeds {u : Input} {n : Nat} (h : ordered u n) : realOrdered (embed u) n := by
  unfold embed
  refine ⟨?_,fun m i a b => Nat.mul_le_mul_left _ (h.2 i a b),0,?_⟩
  · intro m i _ _
    left
    dsimp
    rw [Nat.pow_succ,Nat.mul_comm (2^m),Nat.mul_assoc]
  · intro m _ i a b
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (h.1 i a b)

def homogeneous (f : Input → Nat) := ∀ u m, f (embed u m) = 2^m * f u

theorem sumScale (p : Word) (i : Letter) : homogeneous (fun u => total u i p) := by
  intro u m
  induction p with
  | nil => simp [total]
  | cons a p ih =>
    simp only [total] at *
    rw [ih,Nat.mul_add]
    split <;> simp [embed]

theorem rangeScale (p : Word) : homogeneous (J p) := by
  intro u m
  unfold J spread
  have hs (i : Letter) : total (embed u m) i p = 2^m * total u i p := sumScale p i u m
  have mx (a b : Nat) : 2^m * max a b = max (2^m * a) (2^m * b) := by
    rcases Nat.le_total a b with h|h
    · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_left _ h)]
  have mn (a b : Nat) : 2^m * min a b = min (2^m * a) (2^m * b) := by
    rcases Nat.le_total a b with h|h
    · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.mul_le_mul_left _ h)]
    · rw [Nat.min_eq_right h,Nat.min_eq_right (Nat.mul_le_mul_left _ h)]
  rw [hs 0,hs 1,hs 2,
    Nat.mul_sub,mx,mx,mn,mn]

theorem transfer {n : Nat} {f g : Input → Nat} (hf : homogeneous f) (hg : homogeneous g) :
    (∃ x, realOrdered x n ∧ strict f g x) ↔ (∃ u, ordered u n ∧ f u < g u) := by
  constructor
  · rintro ⟨x,⟨_,mono,K,pos⟩,lt⟩
    obtain ⟨M,h⟩ := lt 0
    exact ⟨x (max K M),⟨pos _ (by omega),mono _⟩,by simpa using h (max K M) (by omega)⟩
  · rintro ⟨u,hu,lt⟩
    refine ⟨embed u,embeds hu,?_⟩
    intro B
    refine ⟨B,?_⟩
    intro m hm
    have hp : m < 2^m := by
      clear hm
      induction m with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have h := Nat.mul_le_mul_left (2^m) (show f u + 1 ≤ g u from lt)
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [hf u m,hg u m]
    omega

theorem equivRev (p : Word) (i j : Letter) : realRev p i j ↔ reversal p i j :=
  transfer (sumScale p i) (sumScale p j)

theorem equivDom (n : Nat) (p q : Word) :
    (∀ x, realOrdered x n → ¬ strict (J p) (J q) x) ↔
    (∀ u, ordered u n → J q u ≤ J p u) := by
  have e := transfer (n:=n) (rangeScale p) (rangeScale q)
  constructor
  · intro h u hu
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨x,hx,v⟩ := e.mpr ⟨u,hu,lt⟩
    exact h x hx v
  · intro h x hx lt
    obtain ⟨u,hu,v⟩ := e.mp ⟨x,hx,lt⟩
    exact Nat.not_lt.mpr (h u hu) v

theorem realThreshold (n : Nat) : realCounterexample n ↔ 11 ≤ n := by
  simp only [realCounterexample,equivRev,equivDom]
  exact threshold n

#print axioms realThreshold
end ThreeWay
