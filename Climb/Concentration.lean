import Std

/-!
An orbit meeting criterion for the ordinary Collatz map.

The inverse-density hypothesis below is a weakened form of Kenny Lau,
https://hexagonmath.org/pdf/2610.00249v2, Theorem 1.3. For target t, take
any positive integer d with 1/d ≤ c(t), then forget the time bounds.
The external theorem is a parameter here. No density proof is imported.

The unresolved direction of the research problem is to establish
Concentration without assuming Collatz. The orbit chosen at each scale
may vary with the scale and need not be known to reach 1.
-/

namespace OrbitConcentration

def step (n : Nat) := if n % 2 = 0 then n / 2 else 3 * n + 1

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | i + 1 => step (orbit x i)

def Hits (x t : Nat) := ∃ i, orbit x i = t
def Meets (x y : Nat) := ∃ i j, orbit x i = orbit y j
def Collatz := ∀ x, 0 < x → Hits x 1

open Classical in
noncomputable def countOdd (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => countOdd P n + if n % 2 = 1 ∧ P n then 1 else 0

noncomputable def misses (N a : Nat) :=
  countOdd (fun s => ¬ Meets s a) N

def TargetDensity :=
  ∀ t : Nat, 0 < t → t % 3 ≠ 0 →
    ∃ d : Nat, 0 < d ∧ ∀ N, N / d ≤ countOdd (fun s => Hits s t) N

-- Arbitrarily large cutoffs, with arbitrarily small relative error.
def Concentration :=
  ∀ d : Nat, 0 < d → ∀ L : Nat,
    ∃ N a : Nat, L ≤ N ∧ 0 < a ∧ misses N a < N / d

private theorem append (x i j : Nat) :
    orbit x (i + j) = orbit (orbit x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

private theorem back {x y : Nat} (h : Hits x y) (hy : Hits y 1) :
    Hits x 1 := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := hy
  exact ⟨i+j, by rw [append, hi, hj]⟩

private theorem forward {x : Nat} (h : Hits x 1) : Hits (step x) 1 := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero =>
    change x = 1 at hi
    subst x
    exact ⟨2, by decide⟩
  | succ i =>
    rw [Nat.add_comm, append] at hi
    exact ⟨i, hi⟩

private theorem sameFate {x y : Nat} (h : Hits x y) :
    Hits x 1 ↔ Hits y 1 := by
  refine ⟨?_, back h⟩
  obtain ⟨i, rfl⟩ := h
  intro hx
  induction i with
  | zero => exact hx
  | succ i ih => exact forward ih

private theorem commonFate {x y : Nat} (m : Meets x y) :
    Hits x 1 ↔ Hits y 1 := by
  obtain ⟨i, j, e⟩ := m
  exact (sameFate (x := x) (y := orbit y j) ⟨i, e⟩).trans
    (sameFate (x := y) (y := orbit y j) ⟨j, rfl⟩).symm

-- A hypothetical failure has a failing iterate outside the multiples of 3.
private theorem failingTarget (x : Nat) (hx : 0 < x) (bad : ¬ Hits x 1) :
    ∃ t : Nat, 0 < t ∧ t % 3 ≠ 0 ∧ ¬ Hits t 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have next : ¬ Hits (step x) 1 := fun h => bad (back ⟨1, rfl⟩ h)
    unfold step at next
    split at next
    · exact ih (x / 2) (by omega) (by omega) next
    · exact ⟨3*x+1, by omega, by omega, next⟩

private theorem count_mono {P Q : Nat → Prop}
    (h : ∀ s, s % 2 = 1 → P s → Q s) (N : Nat) :
    countOdd P N ≤ countOdd Q N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [countOdd, countOdd]
    apply Nat.add_le_add ih
    split
    · next hp => rw [if_pos ⟨hp.1, h n hp.1 hp.2⟩]; exact Nat.le_refl _
    · exact Nat.zero_le _

-- One counterexample forces a fixed loss for EVERY proposed orbit at EVERY scale.
theorem uniform_loss (dens : TargetDensity) (bad : ¬ Collatz) :
    ∃ d : Nat, 0 < d ∧ ∀ N a : Nat, N / d ≤ misses N a := by
  classical
  have witness : ∃ x : Nat, 0 < x ∧ ¬ Hits x 1 := by
    apply Classical.byContradiction
    intro none
    exact bad fun x px => Classical.byContradiction fun fx => none ⟨x, px, fx⟩
  obtain ⟨x, px, fx⟩ := witness
  obtain ⟨t, pt, ut, ft⟩ := failingTarget x px fx
  obtain ⟨b, pb, hb⟩ := dens 1 (by decide) (by decide)
  obtain ⟨c, pc, hc⟩ := dens t pt ut
  refine ⟨max b c, by omega, ?_⟩
  intro N a
  by_cases ha : Hits a 1
  · apply Nat.le_trans (Nat.div_le_div_left (Nat.le_max_right b c) pc)
    apply Nat.le_trans (hc N)
    exact count_mono (fun s _ hs m => ft ((sameFate hs).mp ((commonFate m).mpr ha))) N
  · apply Nat.le_trans (Nat.div_le_div_left (Nat.le_max_left b c) pb)
    apply Nat.le_trans (hb N)
    exact count_mono (fun s _ hs m => ha ((commonFate m).mp hs)) N

theorem collatz_iff_concentration (dens : TargetDensity) :
    Collatz ↔ Concentration := by
  constructor
  · intro all d hd L
    let N := max L d
    refine ⟨N, 1, Nat.le_max_left _ _, by decide, ?_⟩
    have zero : ∀ n, misses n 1 = 0 := by
      intro n
      unfold misses
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [countOdd, ih, if_neg]
        rintro ⟨odd, miss⟩
        obtain ⟨i, hi⟩ := all n (by omega)
        exact miss ⟨i, 0, hi⟩
    rw [zero]
    exact Nat.div_pos (Nat.le_max_right _ _) hd
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨d, hd, bound⟩ := uniform_loss dens bad
    obtain ⟨N, a, _, _, small⟩ := h d hd d
    exact Nat.not_lt_of_ge (bound N a) small

#print axioms uniform_loss
#print axioms collatz_iff_concentration
end OrbitConcentration
