import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact calibration of product evidence for a prespecified reduction

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

Each eligible unit has fixed binary potential defects under control and
treatment. Arms are drawn independently by fair coins. The cohort may have
been selected in response to an alarm before this assignment. The null is
that the total treated potential count is at least p/(p+k) times the
total control potential count, with p positive and k nonnegative. This allows individual effects of either sign.
-/

noncomputable section
namespace TQM

/-- Replacing one control-only and one treatment-only unit by a unit
with both potential defects and a unit with neither increases the mean
product whenever the two multipliers straddle one. -/
theorem overlap (g r : ℝ) (hg : 1 ≤ g) (hr : r ≤ 1) :
    ((1+g)/2) * ((1+r)/2) ≤ (g+r)/2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hr)]

/-- Algebraic core. The counts x,y,z are the numbers of units with
potential defect pairs (1,0), (0,1), (1,1), respectively. -/
theorem null_product (p k : ℕ) (hp : 0 < p)
    (a b d : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hab : a*b ≤ d) (hcurve : a^k*d^p ≤ 1)
    (x y z : ℕ) (hnull : (p+k)*(y+z) ≥ p*(x+z)) :
    a^x * b^y * d^z ≤ 1 := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haux : a^x * d^(y+z) ≤ a^y := by
    have hq : x*p ≤ y*p+k*(y+z) := by nlinarith only [hnull]
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    calc
      a^(x*p) * d^((y+z)*p) ≤ a^(y*p+k*(y+z)) * d^((y+z)*p) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hq) (by positivity)
      _ = a^(y*p) * (a^k*d^p)^(y+z) := by
        rw [pow_add, pow_mul a k, Nat.mul_comm (y+z) p, pow_mul d p, mul_pow, mul_assoc]
      _ ≤ a^(y*p) := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hcurve)
  apply le_of_mul_le_mul_left _ (pow_pos ha' y)
  calc
    a^y * (a^x * b^y * d^z) = a^x * (a*b)^y * d^z := by rw [mul_pow]; ring
    _ ≤ a^x * d^y * d^z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab y) (by positivity))
        (by positivity)
    _ = a^x * d^(y+z) := by rw [pow_add, mul_assoc]
    _ ≤ a^y * 1 := by simpa using haux

inductive Potential where
  | neither | controlOnly | treatedOnly | both
deriving DecidableEq

open Potential

def defect : Potential → Bool → ℕ
  | neither, _ => 0
  | controlOnly, false => 1
  | controlOnly, true => 0
  | treatedOnly, false => 0
  | treatedOnly, true => 1
  | both, _ => 1

/-- Complete observed defect count in one arm. False denotes control. -/
def observed (arm : Bool) : List Potential → List Bool → ℕ
  | o::os, b::bs => (if b = arm then defect o b else 0) + observed arm os bs
  | _, _ => 0

def evidence (g r : ℝ) (os : List Potential) (bs : List Bool) :=
  g^(observed false os bs) * r^(observed true os bs)

/-- Average over all binary assignment strings of length n. -/
def fair : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (fair n (fun s => f (false::s)) + fair n (fun s => f (true::s))) / 2

theorem fair_mono (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ s, s.length = n → f s ≤ g s) :
    fair n f ≤ fair n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [fair, fair]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (ih _ _ (fun s hs => h _ (by simp [hs])))
      (ih _ _ (fun s hs => h _ (by simp [hs])))

theorem fair_scale (n : ℕ) (f : List Bool → ℝ) (t : ℝ) :
    fair n (fun s => t * f s) = t * fair n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [fair, fair, ih (fun s => f (false::s)), ih (fun s => f (true::s))]
    ring

theorem mean_evidence (g r : ℝ) (os : List Potential) :
    fair os.length (evidence g r os) =
      ((1+g)/2)^(os.count controlOnly) *
      ((1+r)/2)^(os.count treatedOnly) *
      ((g+r)/2)^(os.count both) := by
  induction os with
  | nil => simp [fair, evidence, observed]
  | cons o os ih =>
    have hc : (fun bs => evidence g r (o::os) (false::bs)) =
        fun bs => g^(defect o false) * evidence g r os bs := by
      funext bs
      simp [evidence, observed, pow_add, mul_assoc]
    have ht : (fun bs => evidence g r (o::os) (true::bs)) =
        fun bs => r^(defect o true) * evidence g r os bs := by
      funext bs
      simp [evidence, observed, pow_add, mul_left_comm]
    rw [List.length_cons, fair, hc, ht, fair_scale, fair_scale, ih]
    cases o <;> simp [List.count_cons, defect, pow_succ] <;> ring

def Null (p k : ℕ) (os : List Potential) : Prop :=
  (p+k)*(os.count treatedOnly + os.count both) ≥ p*(os.count controlOnly + os.count both)

/-- Sharp for fixed product multipliers and all finite cohorts. The
witness establishing necessity has k control-only units and p with
both potential defects. -/
theorem calibration_iff (p k : ℕ) (hp : 0 < p)
    (g r : ℝ) (hg : 1 ≤ g) (hr : 0 < r) (hr' : r ≤ 1) :
    (∀ os : List Potential, Null p k os → fair os.length (evidence g r os) ≤ 1) ↔
      ((1+g)/2)^k*((g+r)/2)^p ≤ 1 := by
  constructor
  · intro h
    let witness := List.replicate k controlOnly ++ List.replicate p both
    have hn : Null p k witness := by
      simp [Null, witness, List.count_append, List.count_replicate, Nat.add_comm, Nat.mul_comm]
    have hw := h witness hn
    rw [mean_evidence] at hw
    simpa [witness, List.count_append, List.count_replicate] using hw
  · intro h os hn
    rw [mean_evidence]
    exact null_product p k hp _ _ _ (by linarith) (by positivity) (by linarith)
      (overlap _ _ hg hr') h _ _ _ hn

/-- The rational tilts in the implementation lie on the boundary.
Admissibility also requires the treated multiplier to be positive. -/
theorem tilt_identity (p k : ℕ) (s : ℝ) (hs : 0 < s) :
    let g := 2*s^p - 1
    let r := 1 + 2*(1/s^k - s^p)
    ((1+g)/2)^k * ((g+r)/2)^p = 1 := by
  dsimp only
  rw [show (1+(2*s^p-1))/2 = s^p by ring,
    show (2*s^p-1+(1+2*(1/s^k-s^p)))/2 = 1/s^k by ring,
    div_pow, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k p]
  field_simp

theorem fair_affine (n : ℕ) (f : List Bool → ℝ) (a b : ℝ) :
    fair n (fun s => a + b * f s) = a + b * fair n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [fair, fair, ih (fun s => f (false::s)), ih (fun s => f (true::s))]
    ring

/-- Transfer from a conditional budget to a bound on the unconditional
probability, averaging over fair assignment. The function q denotes the
probability of ever certifying given each assignment. -/
theorem budget_transfer (p k : ℕ) (hp : 0 < p)
    (g r α τ : ℝ) (hg : 1 ≤ g) (hr : 0 < r) (hr' : r ≤ 1)
    (hα : 0 ≤ α) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hcurve : ((1+g)/2)^k*((g+r)/2)^p ≤ 1)
    (os : List Potential) (hn : Null p k os) (q : List Bool → ℝ)
    (hq : ∀ s, s.length = os.length → q s ≤ α * (τ + (1-τ)*evidence g r os s)) :
    fair os.length q ≤ α := by
  apply (fair_mono _ _ _ hq).trans
  rw [fair_scale, fair_affine]
  apply mul_le_of_le_one_right hα
  have h := (calibration_iff p k hp g r hg hr hr').mpr hcurve os hn
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hτ.2) h]

/-- The local budget may use a lower bound on control defects and an
upper bound on treated defects. The cap at one only reduces this budget. -/
theorem conservative_budget (g r α τ : ℝ) (hg : 1 ≤ g) (hr : 0 < r)
    (hr' : r ≤ 1) (hα : 0 ≤ α) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (os : List Potential) (s : List Bool) (C T H : ℕ)
    (hc : C ≤ observed false os s) (ht : observed true os s ≤ T+H) :
    min 1 (α * (τ + (1-τ)*(g^C*r^(T+H)))) ≤
      α * (τ + (1-τ)*evidence g r os s) := by
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ hα
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hτ.2)
  have hg' := zero_le_one.trans hg
  exact mul_le_mul (pow_le_pow_right₀ hg hc)
    (pow_le_pow_of_le_one hr.le hr' ht) (by positivity) (by positivity)

/-- The combined statement assumes that the audit meets its local budget.
The audit algorithm and the randomized inspection order require separate
verification. No independence of the reported counts from assignment
is required. -/
theorem capped_transfer (p k : ℕ) (hp : 0 < p)
    (g r α τ : ℝ) (hg : 1 ≤ g) (hr : 0 < r) (hr' : r ≤ 1)
    (hα : 0 ≤ α) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hcurve : ((1+g)/2)^k*((g+r)/2)^p ≤ 1)
    (os : List Potential) (hn : Null p k os) (q : List Bool → ℝ)
    (C T H : List Bool → ℕ)
    (hc : ∀ s, s.length = os.length → C s ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ T s + H s)
    (hq : ∀ s, s.length = os.length →
      q s ≤ min 1 (α * (τ + (1-τ)*(g^(C s)*r^(T s+H s))))) :
    fair os.length q ≤ α := by
  apply budget_transfer p k hp g r α τ hg hr hr' hα hτ hcurve os hn q
  exact fun s hs => (hq s hs).trans
    (conservative_budget g r α τ hg hr hr' hα hτ os s _ _ _ (hc s hs) (ht s hs))

/-- If complete verification could not certify at this assignment, cap
the chance of a favorable audit at an additional fixed level γ. -/
def guardCap (γ A : ℝ) : ℝ := if 1 ≤ A then 1 else min γ A

theorem guard_le (γ A : ℝ) : guardCap γ A ≤ min 1 A := by
  unfold guardCap
  split
  next h => exact le_min le_rfl h
  next h => exact le_min ((min_le_right _ _).trans (le_of_not_ge h)) (min_le_right _ _)

/-- The first conclusion holds separately at every assignment for which
even honest full counts miss the evidence threshold. It does not require
the null. -/
theorem guard_at_assignment (g r α τ γ : ℝ) (hg : 1 ≤ g) (hr : 0 < r)
    (hr' : r ≤ 1) (hα : 0 ≤ α) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (os : List Potential) (s : List Bool) (C T H : ℕ)
    (hc : C ≤ observed false os s) (ht : observed true os s ≤ T+H)
    (hhonest : α * (τ + (1-τ)*evidence g r os s) < 1) :
    guardCap γ (α * (τ + (1-τ)*(g^C*r^(T+H)))) ≤ γ := by
  have h := (conservative_budget g r α τ hg hr hr' hα hτ os s C T H hc ht).trans_lt hhonest
  unfold guardCap
  split
  next hA => exact (not_le_of_gt h (le_min le_rfl hA)).elim
  · exact min_le_left _ _

/-- Fixed-assignment and overall guarantees for the guarded local rule.
The probability of certification given each assignment is denoted by q.
As above, the audit must meet its stated local budget. -/
theorem guarded_transfer (p k : ℕ) (hp : 0 < p)
    (g r α τ γ : ℝ) (hg : 1 ≤ g) (hr : 0 < r) (hr' : r ≤ 1)
    (hα : 0 ≤ α) (hτ : τ ∈ Set.Icc (0:ℝ) 1) (_hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hcurve : ((1+g)/2)^k*((g+r)/2)^p ≤ 1)
    (os : List Potential) (hn : Null p k os) (q : List Bool → ℝ)
    (C T H : List Bool → ℕ)
    (hc : ∀ s, s.length = os.length → C s ≤ observed false os s)
    (ht : ∀ s, s.length = os.length → observed true os s ≤ T s + H s)
    (hq : ∀ s, s.length = os.length →
      q s ≤ guardCap γ (α * (τ + (1-τ)*(g^(C s)*r^(T s+H s))))) :
    (∀ s, s.length = os.length → α * (τ + (1-τ)*evidence g r os s) < 1 → q s ≤ γ) ∧
    fair os.length q ≤ α := by
  constructor
  · intro s hs hhonest
    exact (hq s hs).trans (guard_at_assignment g r α τ γ hg hr hr' hα hτ os s
      _ _ _ (hc s hs) (ht s hs) hhonest)
  · apply capped_transfer p k hp g r α τ hg hr hr' hα hτ hcurve os hn q C T H hc ht
    exact fun s hs => (hq s hs).trans (guard_le _ _)

/-- The implementation's default multipliers satisfy the exact boundary. -/
theorem default_tilt :
    let s : ℝ := 103/100
    let g := 2*s^4-1
    let r := 1+2*(1/s-s^4)
    1 ≤ g ∧ 0 < r ∧ r ≤ 1 ∧ ((1+g)/2)*((g+r)/2)^4 = 1 := by
  norm_num

#print axioms null_product
#print axioms mean_evidence
#print axioms calibration_iff
#print axioms tilt_identity
#print axioms budget_transfer
#print axioms conservative_budget
#print axioms capped_transfer
#print axioms guard_at_assignment
#print axioms guarded_transfer
#print axioms default_tilt
end TQM
