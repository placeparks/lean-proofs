import Std

/-!
# Local rigidity of a two-conflict word of length 539

SchurLab · Hannan Shoukat · Developed and formalized by OpenAI Codex.
This is a distance bound around one explicitly specified near miss.
The two original conflicts are 145+145=290 and 145+290=435.
Every sum-free six-colouring differs in at least 45 positions. Even a
six-colouring with at most one unordered violation needs 34 changes.
It gives no upper bound for the sixth Schur number.

A changed position u taking colour k forces additional changes. Each old
k-pair (a,b) completing a triple with u must lose at least one endpoint.
Disjoint pairs are counted together with forced singletons. Branch on
a further pair if the packing falls short. The table scores only guide
the search. Every packing and split is checked independently of the scores.

For at most one conflict, temporarily assign a seventh colour to one
position of that conflict, distinct from the root change. This costs at
most one extra edit. The tree permits this colour at most once.

The finite evaluations use native_decide and trust the compiler and runtime.
-/

namespace SchurLab.Near


abbrev Word := Nat → Nat
abbrev Pair := Nat × Nat

def Valid539 (f : Word) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 539 → 1 ≤ f i ∧ f i ≤ 7) ∧
  (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 539 → ¬ (f x = f y ∧ f y = f (x + y)))

def edits (w f : Word) : Nat :=
  (List.range' 1 539).countP (fun i => w i != f i)

def support (p : Pair) : List Nat :=
  if p.1 = p.2 then [p.1] else [p.1, p.2]

def rule (w : Word) (_c u k : Nat) (p : Pair) : Bool :=
  let a := p.1
  let b := p.2
  decide (1 ≤ a ∧ a ≤ 539 ∧ 1 ≤ b ∧ b ≤ 539 ∧
    ((a = u ∧ w a ≠ k) ∨
     (w a = k ∧ w b = k ∧ (a + b = u ∨ a + u = b ∨ u + u = a))))

def realized (f : Word) (moves : List Pair) : Prop :=
  ∀ p ∈ moves, 1 ≤ p.1 ∧ p.1 ≤ 539 ∧ f p.1 = p.2

def usable (w : Word) (c : Nat) (moves : List Pair) (p : Pair) : Bool :=
  moves.any fun m => rule w c m.1 m.2 p

def packing (w : Word) (c : Nat) (moves ps : List Pair) : Bool :=
  decide (ps.flatMap support).Nodup && ps.all (usable w c moves)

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
    (hf : Valid539 f) (hu : 1 ≤ u) (hl : u ≤ 539)
    (hr : rule w 0 u (f u) p = true) :
    0 < (support p).countP (fun i => w i != f i) := by
  rcases p with ⟨a,b⟩
  simp only [rule, decide_eq_true_eq] at hr
  obtain ⟨ha, ha', hb, hb', h⟩ := hr
  apply List.countP_pos_iff.mpr
  by_cases ea : w a = f a
  · by_cases eb : w b = f b
    · exfalso
      rw [ea, eb] at h
      rcases h with ⟨ac, bc⟩ | ⟨ak, bk, hs | hs | hs⟩
      · exact bc (congrArg f ac)
      · exact hf.2 a b ha hb (by omega) ⟨ak.trans bk.symm, by rw [hs, bk]⟩
      · exact hf.2 a u ha hu (by omega) ⟨ak, by rw [hs, bk]⟩
      · exact hf.2 u u hu hu (by omega) ⟨rfl, by rw [hs, ak]⟩
    · exact ⟨b, by simp [support]; split <;> simp_all, by simp [eb]⟩
  · exact ⟨a, by simp [support]; split <;> simp, by simp [ea]⟩

theorem packing_sound {w f : Word} {moves ps : List Pair}
    (hf : Valid539 f) (hm : realized f moves)
    (h : packing w 0 moves ps = true) :
    ps.length ≤ edits w f := by
  obtain ⟨hn, hr⟩ := Bool.and_eq_true_iff.mp h
  have keys : ps.flatMap support ⊆ List.range' 1 539 := by
    intro i hi
    obtain ⟨⟨a,b⟩, hp, hi⟩ := List.mem_flatMap.mp hi
    have available := List.all_eq_true.mp hr _ hp
    obtain ⟨m, _, rb⟩ := List.any_eq_true.mp available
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
    obtain ⟨m, mem, r⟩ := List.any_eq_true.mp head
    obtain ⟨hu, hl, he⟩ := hm m mem
    rw [← he] at r
    have positive := forced hf hu hl r
    have lower := ih tail
    rw [List.length_cons, List.flatMap_cons, List.countP_append]
    omega

-- Propose disjoint pairs. The proof above verifies the output from scratch.
def rawCandidates (w : Word) (m : Pair) : List Pair :=
  let u := m.1
  let k := m.2
  let singles := [(2*u, 2*u), (u/2, u/2)]
  let sums := (List.range' 1 ((u-1)/2)).map (fun i => (i, u-i))
  let diffs := (List.range' 1 (539-u)).map (fun i => (i, u+i))
  let validPair := fun (p : Pair) =>
    let a := p.1
    let b := p.2
    decide (1 ≤ a ∧ b ≤ 539 ∧ w a = k ∧ w b = k ∧
      (a + b = u ∨ a + u = b ∨ u + u = a))
  (singles ++ sums ++ diffs).filter validPair

def table (w : Word) : Array (List Pair) :=
  ((List.range (540*8)).map (fun n => rawCandidates w (n/8,n%8))).toArray

def reference : String := "12145233534152554214121332434221514132353215122412454131323445251413422332243141555443131324542142245123532314551224342133214324552514353325412161214523152415455423412133243442155413235331542241245413131344515141342233124314155544326132454614226512353631425622634663321632466661425632546666161652316161665662666266364366666646363633654226666642666666661664666666366666466654666366265426666466666626666616246623666646645515646533366121662646663532654654614161362634221554162353326426412454631353445251413422331243141555443131334542142245123"

def digits : Array Nat := (reference.toList.map (fun ch => ch.toNat - '0'.toNat)).toArray
def original (i : Nat) : Nat := digits.getD (i-1) 0

def saved : Array (List Pair) := table original
def candidates (_w : Word) (m : Pair) : List Pair :=
  saved.getD (m.1*8+m.2) []

def greedy (w : Word) (moves : List Pair) : List Pair :=
  let pool := (moves.map (fun m => (m.1,m.1))) ++ moves.flatMap (candidates w)
  let step := fun (acc : List Pair) (p : Pair) =>
    if acc.any (fun q => p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2)
    then acc else p :: acc
  pool.foldl step []

def pack (w : Word) (_c : Nat) (moves : List Pair) : List Pair :=
  greedy w moves

def leaf (w : Word) (goal c : Nat) (moves : List Pair) : Bool :=
  let ps := pack w c moves
  let qs := pack w c moves.reverse
  (decide (goal ≤ ps.length) && packing w c moves ps) ||
  (decide (goal ≤ qs.length) && packing w c moves qs)

theorem leaf_sound {w f : Word} {goal : Nat} {moves : List Pair} (hf : Valid539 f)
    (hm : realized f moves) (h : leaf w goal 0 moves = true) :
    goal ≤ edits w f := by
  simp only [leaf, Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  rcases h with ⟨hl, ok⟩ | ⟨hl, ok⟩ <;>
    exact Nat.le_trans hl (packing_sound hf hm ok)

def scores : Array Nat := #[0,8,11,6,12,6,2,11,1,10,1,8,7,12,1,8,10,8,17,3,15,6,8,3,12,3,5,3,11,14,3,24,5,14,1,5,6,10,6,7,9,2,2,4,19,1,9,4,13,26,10,4,6,12,1,2,6,9,1,2,9,11,3,1,16,13,1,6,18,1,6,4,8,10,4,7,1,18,5,1,12,14,1,3,10,5,1,2,11,5,1,1,12,4,5,7,24,10,3,8,1,16,5,2,4,7,4,3,10,5,4,1,11,3,19,2,13,9,2,3,1,10,1,7,5,14,1,12,6,5,6,1,7,6,10,1,10,1,7,3,3,10,3,8,5,19,6,8,3,10,7,3,7,1,8,1,5,6,9,1,5,6,6,13,1,13,8,5,2,10,2,2,4,6,9,1,11,2,13,1,2,4,7,3,4,9,2,2,3,6,1,5,3,6,4,5,4,4,7,1,1,4,10,2,1,6,4,3,1,4,4,1,4,4,1,5,2,6,4,2,4,1,3,2,1,4,2,1,2,2,4,2,1,1,3,2,1,4,1,3,1,3,3,2,3,1,3,2,2,3,2,2,1,2,2,2,1,2,1,2,1,1,2,2,1,2,2,1,2,2,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,1,23,2,1,2,1,2,2,2,1,1,1,1,2,1,1,2,1,1,2,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,3,1,2,1,1,2,1,1,1,1,1,2,1,1,1,2,2,1,2,1,1,1,1,2,1,1,1,1,2,2,2,25,1,2,2,2,1,1,1,1,2,1,1,1,2,1,1,2,2,1,2,2,2,1,1,2,1,2,1,1,2,1,3,2,2,1,1,2,1,2,1,2,1,1,1,1,1,1,1,2,2,3,2,2,1,1,1,3,3,1,1,2,2,2,1,2,2,1,2,4,1,3,3,3,2,2,3,1,2,3,1,5,5,2,1,3,3,2,1,3,2,2,1,6,4,2,3,3,6,2,5,1,4,4,2,2]

def score (p : Pair) : Nat :=
  let i := scores.getD p.1 0
  let j := scores.getD p.2 0
  min i j * 1000 + (if p.1 = p.2 then 900 else max i j)

def pick (w : Word) (moves : List Pair) : Pair :=
  let pool := moves.flatMap (candidates w)
  pool.foldl (fun best p =>
    if moves.any (fun m => p.1 == m.1 || p.2 == m.1) || score best ≥ score p then best else p)
    (0,1)

def Extra (f : Word) (cap : Nat) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 539 → f i ≤ cap) ∧
  (∀ i j, 1 ≤ i → i ≤ 539 → 1 ≤ j → j ≤ 539 → f i = 7 → f j = 7 → i = j)

def tree (w : Word) (goal cap : Nat) (moves : List Pair) : Nat → Bool
  | 0 => leaf w goal 0 moves
  | fuel+1 =>
    leaf w goal 0 moves ||
    (let p := pick w moves
     usable w 0 moves p &&
      ((support p).all fun u => (List.range' 1 cap).all fun k =>
        k == w u || (k == 7 && moves.any (fun m => m.2 == 7 && m.1 != u)) ||
        tree w goal cap (moves ++ [(u,k)]) fuel))

theorem tree_sound {w f : Word} {goal cap fuel : Nat} {moves : List Pair}
    (hf : Valid539 f) (he : Extra f cap) (hm : realized f moves)
    (ht : tree w goal cap moves fuel = true) : goal ≤ edits w f := by
  induction fuel generalizing moves with
  | zero => exact leaf_sound hf hm ht
  | succ fuel ih =>
    rw [tree, Bool.or_eq_true] at ht
    rcases ht with leafOK | expand
    · exact leaf_sound hf hm leafOK
    obtain ⟨ha, nodes⟩ := Bool.and_eq_true_iff.mp expand
    obtain ⟨m, mem, r⟩ := List.any_eq_true.mp ha
    obtain ⟨hu, hl, eq⟩ := hm m mem
    rw [← eq] at r
    obtain ⟨u, inside, ne⟩ := List.countP_pos_iff.mp (forced hf hu hl r)
    have bounds : 1 ≤ u ∧ u ≤ 539 := by
      simp only [rule, decide_eq_true_eq] at r
      simp only [support] at inside
      split at inside <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at inside <;> omega
    have fu : f u ∈ List.range' 1 cap := by
      have := hf.1 u bounds.1 bounds.2
      have := he.1 u bounds.1 bounds.2
      exact List.mem_range'.mpr ⟨f u-1, by omega, by omega⟩
    have row := List.all_eq_true.mp nodes u inside
    have child := List.all_eq_true.mp row _ fu
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true_iff, List.any_eq_true,
      bne_iff_ne] at child
    rcases child with (old | ⟨seven, q, hq, eq7, diff⟩) | sub
    · simp [old] at ne
    · obtain ⟨lq, hq', fq⟩ := hm q hq
      exact absurd (he.2 q.1 u lq hq' bounds.1 bounds.2 (fq.trans eq7) seven) diff
    apply ih _ sub
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hm p h
    · rw [List.mem_singleton.mp h]
      exact ⟨bounds.1, bounds.2, rfl⟩


def checked (goal cap fuel : Nat) (roots : List Nat) : Bool :=
  roots.all (fun u => (List.range' 1 5).all (fun k => tree original goal cap [(u,k)] fuel))

theorem zeroCheck : checked 45 6 13 [145,290] = true := by native_decide
theorem oneCheck : checked 35 7 19 [145,290,435] = true := by native_decide

def Six (f : Word) : Prop := ∀ i, 1 ≤ i → i ≤ 539 → 1 ≤ f i ∧ f i ≤ 6

def NoConflict (f : Word) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 539 → ¬ (f x = f y ∧ f y = f (x + y))

def AtMostOne (f : Word) : Prop :=
  ∃ a b, ∀ x y, 1 ≤ x → 1 ≤ y → x ≤ y → x + y ≤ 539 →
    f x = f y → f y = f (x+y) → x = a ∧ y = b

theorem start {f : Word} {cap fuel goal : Nat} {roots : List Nat}
    (hf : Valid539 f) (he : Extra f cap) (hc : checked goal cap fuel roots = true)
    (u : Nat) (hu : u ∈ roots) (lo : 1 ≤ u) (hi : u ≤ 539) (hk : f u ≤ 5) :
    goal ≤ edits original f := by
  have palette := hf.1 u lo hi
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hc _ hu) (f u)
    (List.mem_range'.mpr ⟨f u-1, by omega, by omega⟩)
  apply tree_sound hf he _ ok
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact ⟨lo,hi,rfl⟩

theorem zeroDistance (f : Word) (h : Six f) (hn : NoConflict f) :
    45 ≤ edits original f := by
  have hf : Valid539 f := ⟨fun i a b => by have := h i a b; omega, hn⟩
  have he : Extra f 6 := by
    refine ⟨fun i a b => (h i a b).2, ?_⟩
    intro i j a b
    have := h i a b
    omega
  have h1 := h 145 (by decide) (by decide)
  have h2 := h 290 (by decide) (by decide)
  by_cases ha : f 145 = 6
  · have hb : f 290 ≠ 6 := by
      intro e
      exact hn 145 145 (by decide) (by decide) (by decide) ⟨rfl, ha.trans e.symm⟩
    exact start hf he zeroCheck 290 (by simp) (by decide) (by decide) (by omega)
  exact start hf he zeroCheck 145 (by simp) (by decide) (by decide) (by omega)

def mask (f : Word) (e i : Nat) : Nat := if i = e then 7 else f i

theorem mask_cost (w f : Word) (e : Nat) :
    edits w (mask f e) ≤ edits w f + 1 := by
  unfold edits
  generalize hl : List.range' 1 539 = xs
  have nd : xs.Nodup := by rw [← hl]; exact List.nodup_range' ..
  clear hl
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons, List.countP_cons]
    by_cases h : i = e
    · subst i
      have eq : xs.countP (fun j => w j != mask f e j) =
          xs.countP (fun j => w j != f j) := by
        apply List.countP_congr
        intro j hj
        have ne : j ≠ e := by intro eq; exact fresh (eq ▸ hj)
        simp [mask, ne]
      rw [eq]
      split <;> split <;> omega
    · have := ih nd
      rw [show mask f e i = f i from if_neg h]
      omega

theorem oneDistance (f : Word) (h : Six f) (hn : AtMostOne f) :
    34 ≤ edits original f := by
  obtain ⟨a,b,bad⟩ := hn
  have changed : ∃ u ∈ [145,290,435], 1 ≤ u ∧ u ≤ 539 ∧ f u ≤ 5 := by
    have h1 := h 145 (by decide) (by decide)
    have h2 := h 290 (by decide) (by decide)
    have h3 := h 435 (by decide) (by decide)
    by_cases ha : f 145 = 6
    · by_cases hb : f 290 = 6
      · by_cases hc : f 435 = 6
        · have p := bad 145 145 (by decide) (by decide) (by decide) (by decide)
            rfl (ha.trans hb.symm)
          have q := bad 145 290 (by decide) (by decide) (by decide) (by decide)
            (ha.trans hb.symm) (hb.trans hc.symm)
          omega
        exact ⟨435, by simp, by omega, by omega, by omega⟩
      exact ⟨290, by simp, by omega, by omega, by omega⟩
    exact ⟨145, by simp, by omega, by omega, by omega⟩
  obtain ⟨u,mem,lo,hi,col⟩ := changed
  let e := if a ≠ u then a else if b = 0 then 0 else a+b
  have ne : u ≠ e := by unfold e; split <;> first | omega | (split <;> omega)
  have ordered : ∀ x y, 1 ≤ x → 1 ≤ y → x ≤ y → x+y ≤ 539 →
      ¬ (mask f e x = mask f e y ∧ mask f e y = mask f e (x+y)) := by
    intro x y hx hy hxy hz hc
    have := h x hx (by omega)
    have := h y hy (by omega)
    have := h (x+y) (by omega) hz
    simp only [mask] at hc
    have unmasked : x ≠ e ∧ y ≠ e ∧ x+y ≠ e ∧ f x = f y ∧ f y = f (x+y) := by
      split at hc <;> split at hc <;> split at hc <;> omega
    obtain ⟨xe,_,ze,ex,ey⟩ := unmasked
    have := bad x y hx hy hxy hz ex ey
    have eq : e = x ∨ e = x+y := by unfold e; split <;> first | omega | (split <;> omega)
    omega
  have valid : Valid539 (mask f e) := by
    constructor
    · intro i l r
      have := h i l r
      unfold mask
      split <;> omega
    · intro x y hx hy hz hc
      by_cases xy : x ≤ y
      · exact ordered x y hx hy xy hz hc
      exact ordered y x hy hx (by omega) (by omega)
        ⟨hc.1.symm, by rw [Nat.add_comm y x]; exact hc.1.trans hc.2⟩
  have extra : Extra (mask f e) 7 := by
    refine ⟨fun i l r => (valid.1 i l r).2, ?_⟩
    intro i j li ri lj rj ei ej
    have := h i li ri
    have := h j lj rj
    unfold mask at ei ej
    split at ei <;> split at ej <;> omega
  have lower := start valid extra oneCheck u mem lo hi (by simpa [mask, ne] using col)
  have upper := mask_cost original f e
  omega

#print axioms tree_sound
#print axioms zeroDistance
#print axioms oneDistance

end SchurLab.Near
