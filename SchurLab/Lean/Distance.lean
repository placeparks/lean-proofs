import Std

/-!
# Forced changes relative to a 538-colouring

SchurLab · Hannan Shoukat · Developed and formalized by OpenAI Codex.
Reference word: Adam McKenna, The sixth Schur number is at least 538,
Figure 1, https://doi.org/10.5281/zenodo.23937655
https://github.com/mysticflounder/schur-538
https://creativecommons.org/licenses/by/4.0/ · digits joined as one string.

Choose a colour c for 539. Each old c-pair summing to 539 forces an edit.
Pick one such pair. At least one endpoint u changes to another colour k.
More old k-pairs now force edits: together with u they form a Schur triple.
The checked packing combines both kinds of pair and uses every old position
at most once. A singleton is a single position serving as both endpoints.

The finite certificate below enumerates both choices of u and all five k
for each c. It does not assume that the heuristic used to find disjoint
pairs is optimal. It does not prove or disprove existence at length 539.
-/

namespace SchurLab.Distance

abbrev Word := Nat → Nat
abbrev Pair := Nat × Nat

def Valid539 (f : Word) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 539 → 1 ≤ f i ∧ f i ≤ 6) ∧
  (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 539 → ¬ (f x = f y ∧ f y = f (x + y)))

def edits (w f : Word) : Nat :=
  (List.range' 1 538).countP (fun i => w i != f i)

def support (p : Pair) : List Nat :=
  if p.1 = p.2 then [p.1] else [p.1, p.2]

def rule (w : Word) (c u k : Nat) (p : Pair) : Bool :=
  let a := p.1
  let b := p.2
  decide (1 ≤ a ∧ a ≤ 538 ∧ 1 ≤ b ∧ b ≤ 538 ∧
    ((w a = c ∧ w b = c ∧ a + b = 539) ∨
     (w a = k ∧ w b = k ∧ (a + b = u ∨ a + u = b ∨ u + u = a))))

def packing (w : Word) (c u k : Nat) (ps : List Pair) : Bool :=
  decide (ps.flatMap support).Nodup && ps.all (rule w c u k)

theorem count_subset {xs ys : List Nat} (p : Nat → Bool)
    (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.countP p ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have sub : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hb))
    have h := ih hn sub
    have mem : a ∈ ys := hs (List.mem_cons_self ..)
    rw [(List.perm_cons_erase mem).countP_eq p, List.countP_cons, List.countP_cons]
    exact Nat.add_le_add_right h _

theorem forced {w f : Word} {u : Nat} {p : Pair}
    (hf : Valid539 f) (hu : 1 ≤ u) (hl : u ≤ 538)
    (hr : rule w (f 539) u (f u) p = true) :
    0 < (support p).countP (fun i => w i != f i) := by
  rcases p with ⟨a,b⟩
  simp only [rule, decide_eq_true_eq] at hr
  obtain ⟨ha, ha', hb, hb', h⟩ := hr
  apply List.countP_pos_iff.mpr
  by_cases ea : w a = f a
  · by_cases eb : w b = f b
    · exfalso
      rw [ea, eb] at h
      rcases h with ⟨ac, bc, hs⟩ | ⟨ak, bk, hs | hs | hs⟩
      · exact hf.2 a b ha hb (by omega) ⟨ac.trans bc.symm, hs.symm ▸ bc⟩
      · exact hf.2 a b ha hb (by omega) ⟨ak.trans bk.symm, by rw [hs, bk]⟩
      · exact hf.2 a u ha hu (by omega) ⟨ak, by rw [hs, bk]⟩
      · exact hf.2 u u hu hu (by omega) ⟨rfl, by rw [hs, ak]⟩
    · exact ⟨b, by simp [support]; split <;> simp_all, by simp [eb]⟩
  · exact ⟨a, by simp [support]; split <;> simp, by simp [ea]⟩

theorem packing_sound {w f : Word} {u : Nat} {ps : List Pair}
    (hf : Valid539 f) (hu : 1 ≤ u) (hl : u ≤ 538)
    (h : packing w (f 539) u (f u) ps = true) :
    ps.length ≤ edits w f := by
  obtain ⟨hn, hr⟩ := Bool.and_eq_true_iff.mp h
  have keys : ps.flatMap support ⊆ List.range' 1 538 := by
    intro i hi
    obtain ⟨⟨a,b⟩, hp, hi⟩ := List.mem_flatMap.mp hi
    have rb := List.all_eq_true.mp hr _ hp
    simp only [rule, decide_eq_true_eq] at rb
    have ends : i = a ∨ i = b := by
      simp only [support] at hi
      split at hi <;> simp_all
    exact List.mem_range'.mpr ⟨i-1, by omega, by omega⟩
  apply Nat.le_trans _ (count_subset _ (of_decide_eq_true hn) keys)
  clear hn keys h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.all_cons] at hr
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp hr
    have positive := forced hf hu hl head
    have lower := ih tail
    rw [List.length_cons, List.flatMap_cons, List.countP_append]
    omega

-- Propose disjoint pairs. The proof above verifies the output from scratch.
def greedy (w : Word) (u k : Nat) : List Pair :=
  let singles := [(2*u, 2*u), (u/2, u/2)]
  let sums := (List.range' 1 ((u-1)/2)).map (fun i => (i, u-i))
  let diffs := (List.range' 1 (538-u)).map (fun i => (i, u+i))
  let validPair := fun (p : Pair) =>
    let a := p.1
    let b := p.2
    decide (1 ≤ a ∧ b ≤ 538 ∧ w a = k ∧ w b = k ∧
      (a + b = u ∨ a + u = b ∨ u + u = a))
  let pool := (singles ++ sums ++ diffs).filter validPair
  let step := fun (acc : List Pair) (p : Pair) =>
    if acc.any (fun q => p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2)
    then acc else p :: acc
  pool.foldl step []

def pack (w : Word) (c u k : Nat) : List Pair :=
  let forcedPairs := ((List.range' 1 269).map (fun i => (i, 539-i))).filter
    (fun p => w p.1 == c && w p.2 == c)
  forcedPairs ++ greedy w u k

def validateEndpoint (w : Word) (c u goal : Nat) : Bool :=
  (List.range' 1 6).all fun k =>
    k == c || (decide (goal ≤ (pack w c u k).length) && packing w c u k (pack w c u k))

def validate (w : Word) (pivot goal : Nat → Nat) : Bool :=
  (List.range' 1 6).all fun c =>
    let a := pivot c
    let b := 539-a
    decide (1 ≤ a ∧ a ≤ 538 ∧ w a = c ∧ w b = c) &&
    (validateEndpoint w c a (goal c) && validateEndpoint w c b (goal c))

theorem inPalette {f : Word} (hf : Valid539 f) (i : Nat)
    (hi : 1 ≤ i) (hl : i ≤ 539) : f i ∈ List.range' 1 6 := by
  have := hf.1 i hi hl
  exact List.mem_range'.mpr ⟨f i - 1, by omega, by omega⟩

theorem endpoint_sound {w f : Word} {u goal : Nat}
    (hf : Valid539 f) (hu : 1 ≤ u) (hl : u ≤ 538) (change : f u ≠ f 539)
    (checks : validateEndpoint w (f 539) u goal = true) :
    goal ≤ edits w f := by
  unfold validateEndpoint at checks
  have row := List.all_eq_true.mp checks _ (inPalette hf u hu (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, change, false_or,
    Bool.and_eq_true_iff, decide_eq_true_eq] at row
  exact Nat.le_trans row.1 (packing_sound hf hu hl row.2)

theorem validate_sound {w f : Word} {pivot goal : Nat → Nat} (hf : Valid539 f)
    (checks : validate w pivot goal = true) :
    goal (f 539) ≤ edits w f := by
  unfold validate at checks
  have row := List.all_eq_true.mp checks _ (inPalette hf 539 (by decide) (by decide))
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at row
  obtain ⟨⟨ha, ha', _, _⟩, left, right⟩ := row
  by_cases e : f (pivot (f 539)) = f 539
  · apply endpoint_sound hf (by omega) (by omega) _ right
    intro e'
    have he : pivot (f 539) + (539 - pivot (f 539)) = 539 := by omega
    exact hf.2 _ _ ha (by omega) (by omega) ⟨e.trans e'.symm, by rw [he, e']⟩
  · exact endpoint_sound hf ha ha' e left

-- Positions start at 1. Only original positions 1..538 count as edits.
def reference : String := "1214532151415455221412131223442151413435231512441225413135322515141312233421314255522313123452214421513353131415524432213122432215151435332141216142453215141545512141216362141216145641516161626666141316564651614166626616161626666166616666666666666636616166666666666666666666666666666666666366666661666666161666666261666666266616666564656131416666261616156465416121412636121412156451415123542416121412335141515122342213122344255141313523151244122543213132255524131243322131415152235313145221442151325343141512443221312141225545141512354121"

def digits : Array Nat := (reference.toList.map (fun ch => ch.toNat - '0'.toNat)).toArray
def original (i : Nat) : Nat := digits.getD (i-1) 0
def select (c : Nat) : Nat := [49, 18, 68, 20, 33, 145].getD (c-1) 0
def minimum (c : Nat) : Nat := [75, 53, 39, 41, 39, 76].getD (c-1) 0

theorem finiteCheck : validate original select minimum = true := by native_decide

theorem byFinalColour (f : Word) (hf : Valid539 f) :
    minimum (f 539) ≤ edits original f :=
  validate_sound hf finiteCheck

theorem distance (f : Word) (hf : Valid539 f) :
    39 ≤ edits original f := by
  have row : (List.range' 1 6).all (fun c => decide (39 ≤ minimum c)) = true := by decide
  have lower := List.all_eq_true.mp row _ (inPalette hf 539 (by decide) (by decide))
  exact Nat.le_trans (of_decide_eq_true lower) (byFinalColour f hf)

#print axioms validate_sound
#print axioms distance

end SchurLab.Distance
