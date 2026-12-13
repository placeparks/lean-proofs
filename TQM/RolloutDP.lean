import Assignment

/-!
# Exact rollout calibration over every null configuration

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

An assignment payoff table is transformed once along each arm at overlap
zero. The three-stratum counting identity then advances the overlap one
step at a time. Keeping only two triangular layers uses quadratic storage.
All arithmetic on payoff totals and scaled probability bounds is integral.
-/

namespace TQM.RolloutDP

abbrev Grid := Array (Array ℕ)

private def tab {α : Type} (n : ℕ) (f : ℕ → α) : Array α :=
  Array.ofFn (fun i : Fin (n+1) => f i.val)

@[inline] private def atD {α : Type} [Inhabited α] (a : Array α) (i : ℕ) : α :=
  if h : i < a.size then a[i] else default

private theorem atD_tab {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) (i : ℕ)
    (hi : i ≤ n) : atD (tab n f) i = f i := by
  simp [atD, tab, Nat.lt_succ_of_le hi]

private def triangle (n : ℕ) (f : ℕ → ℕ → ℕ) : Grid :=
  tab n fun i => tab (n-i) (f i)

@[inline] private def cell (a : Grid) (x y : ℕ) : ℕ := atD (atD a x) y

private theorem cell_triangle (n : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ)
    (h : x+y ≤ n) : cell (triangle n f) x y = f x y := by
  unfold cell triangle
  rw [atD_tab _ _ _ (by omega), atD_tab _ _ _ (by omega)]

/-- A row of binomial coefficients is shared by all matching convolutions. -/
private def coeff (n : ℕ) : Grid :=
  let fac := tab n Nat.factorial
  tab n fun i => tab i fun j => atD fac i / (atD fac j * atD fac (i-j))

private theorem coeff_correct (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ i) :
    cell (coeff n) i j = i.choose j := by
  unfold cell coeff
  dsimp only
  rw [atD_tab _ _ i hi, atD_tab _ _ j hj, atD_tab _ _ i hi,
    atD_tab _ _ j (by omega), atD_tab _ _ (i-j) (by omega),
    Nat.choose_eq_factorial_div_factorial hj]

/-- Tail-recursive dot product over the first n cells of each row. -/
private def dot (a b : Array ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n+1, acc => dot a b n (acc + atD a n * atD b n)

private theorem dot_eq (a b : Array ℕ) (n acc : ℕ) :
    dot a b n acc = acc + ∑ i ∈ Finset.range n, atD a i * atD b i := by
  induction n generalizing acc with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, ih, Finset.sum_range_succ]
    omega

/-- Transform in y, transposing the result to make both dot products contiguous. -/
private def first (n : ℕ) (b p : Grid) : Grid :=
  triangle n fun y u => dot (atD b y) (atD p u) (y+1) 0

private theorem first_eq (n : ℕ) (pay : ℕ → ℕ → ℕ) (y u : ℕ) (h : y+u ≤ n) :
    cell (first n (coeff n) (triangle n pay)) y u =
      ∑ v ∈ Finset.range (y+1), y.choose v * pay u v := by
  unfold first
  rw [cell_triangle _ _ _ _ h, dot_eq, zero_add]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.mp hv
  exact congrArg₂ Nat.mul (coeff_correct n y v (by omega) (by omega))
    (cell_triangle n pay u v (by omega))

private def base (n : ℕ) (pay : ℕ → ℕ → ℕ) : Grid :=
  let b := coeff n
  let a := first n b (triangle n pay)
  triangle n fun x y => dot (atD b x) (atD a y) (x+1) 0

private theorem base_eq (n : ℕ) (pay : ℕ → ℕ → ℕ) (x y : ℕ) (h : x+y ≤ n) :
    cell (base n pay) x y = assignmentCount pay x y 0 := by
  unfold base
  dsimp only
  rw [cell_triangle _ _ _ _ h, dot_eq, zero_add, assignment_zero]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' := Finset.mem_range.mp hu
  exact congrArg₂ Nat.mul (coeff_correct n x u (by omega) (by omega))
    (first_eq n pay y u (by omega))

private def advance (n : ℕ) (a : Grid) : Grid :=
  triangle n fun x y =>
    cell a (x+1) y + cell a x (y+1) - 2 * cell a x y

private theorem advance_eq (n : ℕ) (pay : ℕ → ℕ → ℕ) (z : ℕ) (a : Grid)
    (ha : ∀ x y, x+y ≤ n+1 → cell a x y = assignmentCount pay x y z)
    (x y : ℕ) (h : x+y ≤ n) :
    cell (advance n a) x y = assignmentCount pay x y (z+1) := by
  unfold advance
  rw [cell_triangle _ _ _ _ h, ha _ _ (by omega), ha _ _ (by omega), ha _ _ (by omega),
    ← assignment_step, Nat.add_sub_cancel]

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

private theorem every_eq (f : ℕ → Bool) (n : ℕ) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, g⟩ i hi
      by_cases e : i = n
      · exact e.symm ▸ h
      · exact g i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

private def layer (n z denom : ℕ) (a : Grid) : Bool :=
  every (fun x => every (fun y =>
    if 5*(y+z) ≥ 4*(x+z) then decide (20 * cell a x y ≤ denom * 2^(x+y+z))
    else true) (n-x+1)) (n+1)

private theorem layer_eq (n z denom : ℕ) (a : Grid) :
    layer n z denom a = true ↔
      ∀ x y, x+y ≤ n → 5*(y+z) ≥ 4*(x+z) → 20 * cell a x y ≤ denom * 2^(x+y+z) := by
  simp only [layer, every_eq]
  constructor
  · intro h x y hxy h0
    have he := h x (by omega) y (by omega)
    rw [if_pos h0, decide_eq_true_eq] at he
    exact he
  · intro h x hx y hy
    split
    next h0 => exact decide_eq_true (h x y (by omega) h0)
    · exact rfl

private def scan (denom : ℕ) : ℕ → ℕ → Grid → Bool
  | 0, z, a => layer 0 z denom a
  | n+1, z, a => layer (n+1) z denom a && scan denom n (z+1) (advance n a)

private theorem scan_eq (pay : ℕ → ℕ → ℕ) (denom n z : ℕ) (a : Grid)
    (ha : ∀ x y, x+y ≤ n → cell a x y = assignmentCount pay x y z) :
    scan denom n z a = true ↔
      ∀ x y k : ℕ, x+y+k ≤ n → 5*(y+(z+k)) ≥ 4*(x+(z+k)) →
        20 * assignmentCount pay x y (z+k) ≤ denom * 2^(x+y+(z+k)) := by
  induction n generalizing z a with
  | zero =>
    rw [scan, layer_eq]
    constructor
    · intro h x y k hk
      have he : k = 0 := by omega
      subst k
      rw [Nat.add_zero, ← ha x y (by omega)]
      exact h x y (by omega)
    · intro h x y hxy
      rw [ha x y hxy]
      exact h x y 0 (by omega)
  | succ n ih =>
    rw [scan, Bool.and_eq_true, layer_eq, ih _ _ (advance_eq n pay z a ha)]
    constructor
    · rintro ⟨h₀,h₁⟩ x y k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, ← ha x y (by omega)]
        exact h₀ x y (by omega)
      | succ k =>
        rw [show z+k.succ = z+1+k by omega]
        exact h₁ x y k (by omega)
    · intro h
      constructor
      · intro x y hxy
        rw [ha x y hxy]
        exact h x y 0 (by omega)
      · intro x y k hk
        rw [show z+1+k = z+k.succ by omega]
        exact h x y k.succ (by omega)

/-- Check every null population with at most N nonneutral opportunities. -/
def check (N denom : ℕ) (pay : ℕ → ℕ → ℕ) : Bool :=
  scan denom N 0 (base N pay)

theorem check_iff (N denom : ℕ) (pay : ℕ → ℕ → ℕ) :
    check N denom pay = true ↔
      ∀ x y z : ℕ, x+y+z ≤ N → 5*(y+z) ≥ 4*(x+z) →
        20 * assignmentCount pay x y z ≤ denom * 2^(x+y+z) := by
  simpa only [check, Nat.zero_add] using scan_eq pay denom N 0 (base N pay) (base_eq N pay)

#print axioms check_iff
end TQM.RolloutDP
