import RealWeights

/-! # Iterated expectations for the moving-sum chart

Histories store the newest reading first. Each step integrates a fresh
independent reading. Ordered functions suffice, even for discrete atoms.
Hannan Shoukat, research direction. Formalization by OpenAI Codex.
-/

noncomputable section
namespace EqualSmooth

abbrev Hist := List ℝ
abbrev Pay := Hist → ℝ

structure Test (f : ℝ → ℝ) : Prop where
  bound : ∀ x, f x ∈ Set.Icc (0:ℝ) 1
  anti : Antitone f

structure Stable (f : Pay) : Prop where
  bound : ∀ h, f h ∈ Set.Icc (0:ℝ) 1
  anti : ∀ {h g}, List.Forall₂ (· ≤ ·) h g → f g ≤ f h

/-- A possibly subprobability integral, applied only to bounded decreasing
functions. A concrete realization by real integration is given separately. -/
structure Law where
  avg : (ℝ → ℝ) → ℝ
  bound : ∀ {f}, Test f → avg f ∈ Set.Icc (0:ℝ) 1
  compare : ∀ {f g}, Test f → Test g → ∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d →
    (∀ x, f x ≤ c * g x + d) → avg f ≤ c * avg g + d

theorem Law.mono (L : Law) {f g} (hf : Test f) (hg : Test g)
    (le : ∀ x, f x ≤ g x) : L.avg f ≤ L.avg g := by
  simpa using L.compare hf hg (c := 1) (d := 0) zero_le_one le_rfl
    (fun x => by simpa using le x)

structure Control (m : ℕ) (L G : Law) (e p : ℝ) : Prop where
  prob : L.avg (fun _ => 1) = 1
  ep : 0 ≤ e
  el : e < 1
  pl : 0 < p
  pu : p ≤ 1
  pow : (1:ℝ) ≤ 2^(2*(m+1))*p^(2*m+1)
  low : ∀ {f g}, Test f → Test g → ∀ {c : ℝ}, 0 ≤ c →
    (∀ x, x ≤ 1+tol m → c*g x ≤ f x) → p*c*L.avg g ≤ L.avg f
  sub : ∀ {f}, Test f → G.avg f ≤ L.avg f
  err : ∀ {f}, Test f → ∀ {b : ℝ}, (∀ x, f x ≤ b) → L.avg f ≤ G.avg f + e*b
  exactGood : ∀ {f}, Test f → ∀ (a b d : ℝ),
    (∀ z : ℝ, |z| ≤ tol m → f ((0:ℝ)+z) = a) →
    (∀ z : ℝ, |z| ≤ tol m → f (1+z) = b) →
    (∀ z : ℝ, |z| ≤ tol m → f (((m:ℝ)+2)+z) = d) →
    G.avg f = ((1-e)/20)*(a+9*b+10*d)
  goodLower : ∀ {f g}, Test f → Test g → ∀ {c : ℝ}, 0 ≤ c →
    (∀ (a : ℕ) (z : ℝ), a=0 ∨ a=1 ∨ a=m+2 → |z| ≤ tol m →
      c*g ((a:ℝ)+z) ≤ f ((a:ℝ)+z)) → c*G.avg g ≤ G.avg f
  add : ∀ {f g u}, Test f → Test g → Test u → ∀ {c : ℝ}, 0 ≤ c →
    (∀ x, f x ≤ g x + c*u x) → L.avg f ≤ L.avg g + c * L.avg u

variable {m : ℕ} (C : Chart m)

def reward (f : Pay) (h : Hist) (x : ℝ) : ℝ :=
  if pass C (x::h) then f (x::h) else 0

def step (L : Law) (f : Pay) (h : Hist) := L.avg (reward C f h)

def walk (L : Law) : ℕ → Pay → Pay
  | 0, f => f
  | n+1, f => step C L (walk L n f)

def run (L : Law) (n : ℕ) := walk C L n (fun _ => 1)
def prob (L : Law) (n : ℕ) := run C L n []

theorem same (h : Hist) : List.Forall₂ (· ≤ ·) h h := by
  induction h with
  | nil => exact .nil
  | cons a l ih => exact .cons le_rfl ih

theorem reward_anti {f : Pay} (hf : Stable f) {h g : Hist} {x y : ℝ}
    (hh : List.Forall₂ (· ≤ ·) h g) (hx : x ≤ y) :
    reward C f g y ≤ reward C f h x := by
  have hr := List.Forall₂.cons hx hh
  unfold reward
  split
  next b => rw [if_pos (pass_down C hr b)]; exact hf.anti hr
  · split
    · exact (hf.bound _).1
    · exact le_rfl

theorem reward_test {f : Pay} (hf : Stable f) (h : Hist) :
    Test (reward C f h) := by
  refine ⟨fun x => ?_, fun _ _ hxy => reward_anti C hf (same h) hxy⟩
  unfold reward
  split
  · exact hf.bound _
  · exact ⟨le_rfl, zero_le_one⟩

theorem step_stable (L : Law) {f : Pay} (hf : Stable f) : Stable (step C L f) :=
  ⟨fun h => L.bound (reward_test C hf h),
   fun {_ _} hh => L.mono (reward_test C hf _) (reward_test C hf _)
    (fun _ => reward_anti C hf hh le_rfl)⟩

theorem walk_stable (L : Law) (n : ℕ) {f : Pay} (hf : Stable f) :
    Stable (walk C L n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_stable C L ih

theorem unit_stable : Stable (fun _ => 1) :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => le_rfl⟩

theorem run_stable (L : Law) (n : ℕ) : Stable (run C L n) :=
  walk_stable C L n unit_stable

theorem step_le (L : Law) {f g : Pay} (hf : Stable f) (hg : Stable g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : Hist)
    (le : ∀ x, pass C (x::h) → f (x::h) ≤ c*g (x::h) + d) :
    step C L f h ≤ c * step C L g h + d := by
  apply L.compare (reward_test C hf h) (reward_test C hg h) hc hd
  intro x
  unfold reward
  split
  next hh => exact le _ hh
  · simpa using hd

theorem walk_le (L : Law) (n : ℕ) {f g : Pay} (hf : Stable f) (hg : Stable g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (le : ∀ h, f h ≤ c*g h + d) (h : Hist) :
    walk C L n f h ≤ c * walk C L n g h + d := by
  induction n generalizing h with
  | zero => exact le _
  | succ n ih =>
    exact step_le C L (walk_stable C L n hf) (walk_stable C L n hg)
      hc hd h (fun _ _ => ih _)

theorem walk_scale (L : Law) (n : ℕ) {f g : Pay} (hf : Stable f) (hg : Stable g)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ h, f h ≤ c*g h) (h : Hist) :
    walk C L n f h ≤ c * walk C L n g h := by
  simpa using walk_le C L n hf hg hc (le_refl (0:ℝ)) (by simpa using le) h

theorem walk_lower (L : Law) (n : ℕ) {f g : Pay} (hf : Stable f) (hg : Stable g)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ h, c*f h ≤ g h) (h : Hist) :
    c * walk C L n f h ≤ walk C L n g h := by
  rcases hc.eq_or_lt with h0|hp
  · rw [← h0, zero_mul]; exact ((walk_stable C L n hg).bound _).1
  · rw [← le_inv_mul_iff₀ hp]
    exact walk_scale C L n hf hg (inv_nonneg.mpr hc)
      (fun x => (le_inv_mul_iff₀ hp).mpr (le x)) h

theorem walk_add (L : Law) (i j : ℕ) (f : Pay) :
    walk C L (i+j) f = walk C L i (walk C L j f) := by
  induction i with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [Nat.succ_add, walk, walk, ih]

theorem run_add (L : Law) (i j : ℕ) :
    run C L (i+j) = walk C L i (run C L j) :=
  walk_add C L i j _

theorem run_succ (L : Law) (n : ℕ) :
    run C L (n+1) = step C L (run C L n) := rfl

theorem prob_anti (L : Law) : Antitone (prob C L) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold prob
  rw [run_add]
  simpa [run] using walk_scale C L n (run_stable C L 1) unit_stable zero_le_one
    (fun h => by simpa using ((run_stable C L 1).bound h).2) []

end EqualSmooth
