import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real-valued survival probabilities, first alarms and the mean

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The event counted by p n is survival through n complete windows. Its
first difference p n - p (n+1) is the mass at waiting time n+1.
-/
open scoped BigOperators
noncomputable section
namespace EqualLimit

/-- A disjoint test block with a positive probability of failure
gives a finite mean. The proof bounds every partial sum directly. -/
theorem finite_wait_factor (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) 1)
    (_ha : Antitone p) (d : ℕ) (_hd : 0 < d) (c : ℝ) (hc : c < 1) (_hc0 : 0 ≤ c)
    (hsub : ∀ n, p (n+d) ≤ p n * c) : Summable p := by
  apply summable_of_sum_range_le (c := (∑ i ∈ Finset.range d, p i) / (1 - c))
    (fun n => (hp n).1)
  intro n
  have a : ∑ i ∈ Finset.range n, p i ≤ ∑ i ∈ Finset.range (d+n), p i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => (hp i).1)
  rw [Finset.sum_range_add] at a
  have b : ∑ i ∈ Finset.range n, p (d+i) ≤ (∑ i ∈ Finset.range n, p i) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => by rw [Nat.add_comm]; exact hsub i)
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  linarith only [a, b]

theorem finite_wait (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) 1)
    (ha : Antitone p) (d : ℕ) (hd : 0 < d) (hc : p d < 1)
    (hsub : ∀ n, p (n+d) ≤ p n * p d) : Summable p :=
  finite_wait_factor p hp ha d hd (p d) hc (hp d).1 hsub

theorem mass_eq (p : ℕ → ℝ) (hs : Summable p) :
    (∑' n, (p n - p (n+1))) = p 0 := by
  rw [hs.tsum_sub ((summable_nat_add_iff 1).2 hs)]
  linarith only [hs.tsum_eq_zero_add]

/-- The first moment exists and equals the survival sum. The rows of
the nonnegative double series telescope, while its column n has n+1
identical nonzero-eligible entries. -/
theorem moment_eq (p : ℕ → ℝ) (hs : Summable p) (hp : ∀ n, 0 ≤ p n) (ha : Antitone p) :
    Summable (fun n : ℕ => ((n:ℝ)+1) * (p n - p (n+1))) ∧
    (∑' n : ℕ, ((n:ℝ)+1) * (p n - p (n+1))) = ∑' n, p n := by
  let f (i n : ℕ) := if i ≤ n then p n - p (n+1) else (0:ℝ)
  have nn (i n : ℕ) : 0 ≤ f i n := by
    unfold f
    split
    · exact sub_nonneg.mpr (ha (Nat.le_succ _))
    · exact le_rfl
  have rows (i : ℕ) : Summable (f i) := by
    apply Summable.of_nonneg_of_le (nn i) _ hs
    intro n
    unfold f
    split
    · exact sub_le_self _ (hp _)
    · exact hp n
  have row (i : ℕ) : ∑' n, f i n = p i := by
    rw [← (rows i).sum_add_tsum_nat_add i]
    have h0 : ∑ j ∈ Finset.range i, f i j = 0 :=
      Finset.sum_eq_zero (fun j hj => if_neg (not_le.mpr (Finset.mem_range.mp hj)))
    rw [h0, zero_add]
    have h := mass_eq (fun n => p (n+i)) ((summable_nat_add_iff i).2 hs)
    simp only [f, Nat.le_add_left, if_true, show ∀ n, n+1+i = n+i+1 by intro n; omega,
      Nat.zero_add] at h ⊢
    exact h
  have col (n : ℕ) : ∑' i, f i n = ((n:ℝ)+1) * (p n - p (n+1)) := by
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun i hi => by
      unfold f
      rw [if_neg (by rw [Finset.mem_range] at hi; omega)])]
    calc
      _ = ∑ _i ∈ Finset.range (n+1), (p n - p (n+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by simp [nsmul_eq_mul, mul_sub]
  have summ : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun z => nn z.1 z.2)).mpr
    refine ⟨rows, ?_⟩
    change Summable (fun i => ∑' n, f i n)
    simp_rw [row]
    exact hs
  have cols := ((summable_prod_of_nonneg
    (f := fun z : ℕ × ℕ => f z.2 z.1) (fun z => nn z.2 z.1)).mp summ.prod_symm).2
  have eq := summ.tsum_comm
  simp_rw [col, row] at eq
  simp_rw [col] at cols
  exact ⟨cols, eq⟩

/-- The first strict excess alone gives the quantitative lower bound.
All later contributions can be compared with the geometric tail. -/
theorem mean_lower (p : ℕ → ℝ) (hs : Summable p) (hp : ∀ n, 0 < p n) (m : ℕ)
    (h : p (m+1) < p m) (δ : ℝ) (hd : 0 < δ)
    (hr : ∀ n ≥ m+1, p (m+1) / p m + δ < p (n+1) / p n) :
    (∑ i ∈ Finset.range m, p i) + (p m)^2/(p m-p (m+1)) + δ*p (m+1) < ∑' n, p n := by
  let r := p (m+1) / p m
  have rp : 0 ≤ r := (div_pos (hp _) (hp _)).le
  have rl : r < 1 := (div_lt_one (hp m)).mpr h
  let u (n : ℕ) := p m * r^n
  let v (n : ℕ) := p (n+m)
  have hu : HasSum u (p m * (1-r)⁻¹) := (hasSum_geometric_of_lt_one rp rl).mul_left _
  have hv : Summable v := (summable_nat_add_iff m).mpr hs
  have e0 : u 0 = v 0 := by simp [u, v]
  have e1 : u 1 = v 1 := by
    have hpm := (hp m).ne'
    simp only [v, u, r, pow_one, Nat.add_comm 1 m]
    field_simp
  have step (n : ℕ) (hn : 1 ≤ n) : (r+δ) * v n < v (n+1) := by
    have z := (lt_div_iff₀ (hp (n+m))).mp (hr (n+m) (by omega))
    unfold v
    rw [show n+1+m = n+m+1 by omega]
    exact z
  have le (n : ℕ) : u n ≤ v n := by
    induction n with
    | zero => exact e0.le
    | succ n ih =>
      by_cases h0 : n = 0
      · subst n; exact e1.le
      have z : u (n+1) = r * u n := by simp only [u, pow_succ]; ring
      rw [z]
      exact le_trans (mul_le_mul_of_nonneg_left ih rp) (le_trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (hp _).le)
        (step n (by omega)).le)
  have e2 : u 2 + δ*p (m+1) < v 2 := by
    rw [show p (m+1) = v 1 by simp [v, Nat.add_comm],
      show u 2 = r * u 1 by simp only [u, pow_two, pow_one]; ring, e1, ← add_mul]
    exact step 1 le_rfl
  have hrest := Summable.tsum_le_tsum (fun i => le (i+3))
    ((summable_nat_add_iff 3).mpr hu.summable) ((summable_nat_add_iff 3).mpr hv)
  have su := hu.summable.sum_add_tsum_nat_add 3
  have sv := hv.sum_add_tsum_nat_add 3
  rw [hu.tsum_eq] at su
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    e0, e1] at su sv
  have eval : p m * (1-r)⁻¹ = (p m)^2 / (p m - p (m+1)) := by
    unfold r
    have eq : (1:ℝ)-p (m+1)/p m = (p m - p (m+1))/p m := by
      rw [sub_div, div_self (hp m).ne']
    rw [eq, inv_div, ← mul_div_assoc, pow_two]
  rw [← hs.sum_add_tsum_nat_add m, ← eval]
  change _ < (∑ i ∈ Finset.range m, p i) + ∑' i, v i
  linarith only [su, sv, hrest, e2]

#print axioms finite_wait_factor
#print axioms finite_wait
#print axioms mass_eq
#print axioms moment_eq
#print axioms mean_lower
end EqualLimit
