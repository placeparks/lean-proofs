import Stages

/-!
# A certified planner for adapting the inspection count to the misses seen

Hannan Shoukat, research direction. Formalization by OpenAI Codex.

The planner builds deterministic nondecreasing schedules. After fixing
earlier looks, it locates the earliest feasible next look by binary search.
All previous chances to pass are included in each budget calculation.
A separate checker permits fast schedules from an untrusted source.
-/

namespace TQM.Stages
open TQM.Clean

/-- Reject an unsafe schedule by replacing it with a schedule that never passes. -/
def checkedPlan (proposal : List ℕ) (m : ℕ) (budget : ℕ → ℕ) : List ℕ :=
  if fits proposal m budget then proposal else []

theorem checkedPlan_fits (proposal : List ℕ) (m : ℕ) (budget : ℕ → ℕ) :
    fits (checkedPlan proposal m budget) m budget = true := by
  unfold checkedPlan
  split
  next h => exact h
  next _ => exact fits_nil m budget

theorem hit_extra (steps : List ℕ) (n : ℕ) (w : List Bool) :
    hit (steps ++ [n]) w = true ↔ hit steps w = true ∨
      (n ≤ w.length ∧ (w.take n).count true ≤ steps.length) := by
  rw [hit_iff, hit_iff]
  constructor
  · rintro ⟨j,k,e,hk⟩
    by_cases hj : j < steps.length
    · rw [List.getElem?_append_left hj] at e
      exact Or.inl ⟨j,k,e,hk⟩
    · have hb := (List.getElem?_eq_some_iff.mp e).choose
      simp only [List.length_append, List.length_singleton] at hb
      have hi : j = steps.length := by omega
      subst j
      rw [List.getElem?_append_right le_rfl] at e
      have he : n = k := by simpa using e
      subst k
      exact Or.inr hk
  · rintro (⟨j,k,e,hk⟩ | hn)
    · exact ⟨j,k,by rw [List.getElem?_append_left
        (List.getElem?_eq_some_iff.mp e).choose]; exact e,hk⟩
    · exact ⟨steps.length,n,by rw [List.getElem?_append_right le_rfl]; simp,hn⟩

private theorem count_take_mono (w : List Bool) {a b : ℕ} (h : a ≤ b) :
    (w.take a).count true ≤ (w.take b).count true := by
  have eq := congrArg (List.count true) (List.take_append_drop a (w.take b))
  rw [List.count_append, List.take_take, Nat.min_eq_left h] at eq
  omega

/-- Delaying the final look cannot add new passing paths. -/
theorem fits_delay (s : List ℕ) (m : ℕ) (budget : ℕ → ℕ)
    {a b : ℕ} (h : a ≤ b) (ha : fits (s ++ [a]) m budget = true) :
    fits (s ++ [b]) m budget = true := by
  rw [fits_iff] at ha ⊢
  intro k hk
  apply le_trans _ (ha k hk)
  apply Finset.card_le_card
  intro w hw
  rw [accepted, Finset.mem_filter, hit_extra] at hw ⊢
  refine ⟨hw.1, ?_⟩
  rcases hw.2 with hw'|⟨hb,hc⟩
  · exact Or.inl hw'
  · exact Or.inr ⟨h.trans hb, (count_take_mono w h).trans hc⟩

private def firstTrue (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then firstTrue test fuel lo mid else firstTrue test fuel (mid+1) hi
    else lo

private theorem first_spec (test : ℕ → Bool)
    (mono : ∀ {a b}, a ≤ b → test a = true → test b = true)
    (fuel lo hi : ℕ) (hb : lo ≤ hi) (hf : hi - lo ≤ fuel) (ht : test hi = true) :
    let n := firstTrue test fuel lo hi
    lo ≤ n ∧ n ≤ hi ∧ test n = true ∧ ∀ k, lo ≤ k → test k = true → n ≤ k := by
  induction fuel generalizing lo hi with
  | zero =>
    have e : hi = lo := by omega
    subst hi
    exact ⟨le_rfl,le_rfl,ht,fun _ hl _ => hl⟩
  | succ fuel ih =>
    rw [firstTrue]
    by_cases h : lo < hi
    · simp only [if_pos h]
      by_cases hx : test ((lo+hi)/2) = true
      · simp only [if_pos hx]
        obtain ⟨hl,hu,hp,he⟩ := ih lo ((lo+hi)/2) (by omega) (by omega) hx
        exact ⟨hl,hu.trans (by omega),hp,he⟩
      · simp only [if_neg hx]
        obtain ⟨hl,hu,hp,he⟩ :=
          ih ((lo+hi)/2+1) hi (by omega) (by omega) ht
        refine ⟨le_trans (by omega) hl,hu,hp,?_⟩
        intro k _ hk
        have hkn : ¬ k ≤ (lo+hi)/2 := fun hle => hx (mono hle hk)
        exact he k (by omega) hk
    · rw [if_neg h]
      have e : hi = lo := by omega
      subst hi
      exact ⟨le_rfl,le_rfl,ht,fun _ hl _ => hl⟩

/-- The extension is eligible once the new index and every earlier
inspection time have been reached. -/
def start (s : List ℕ) : ℕ := max s.length (s.max?.getD 0)

def extend (m : ℕ) (budget : ℕ → ℕ) (s : List ℕ) : List ℕ :=
  let test := fun n => fits (s ++ [n]) m budget
  if start s ≤ m ∧ test m = true then
    s ++ [firstTrue test m (start s) m]
  else s

theorem extend_spec (m : ℕ) (budget : ℕ → ℕ) (s : List ℕ) :
    (extend m budget s = s ∧
      ∀ k, start s ≤ k → k ≤ m → fits (s ++ [k]) m budget ≠ true) ∨
    ∃ n, extend m budget s = s ++ [n] ∧
      start s ≤ n ∧ n ≤ m ∧ fits (s ++ [n]) m budget = true ∧
      ∀ k, start s ≤ k → fits (s ++ [k]) m budget = true → n ≤ k := by
  unfold extend
  dsimp only
  split
  next h =>
    exact Or.inr ⟨_,rfl,first_spec _ (fits_delay s m budget) m
      (start s) m h.1 (by omega) h.2⟩
  next h =>
    exact Or.inl ⟨rfl, fun _ hl hu hk =>
      h ⟨hl.trans hu, fits_delay s m budget hu hk⟩⟩

/-- The stage count is J+1 if the last desired index is J. Once an
extension is impossible, further iterations leave the schedule unchanged. -/
def makePlan (m : ℕ) (budget : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 =>
      let s := makePlan m budget j
      if s.length = j then extend m budget s else s

theorem makePlan_fits (m : ℕ) (budget : ℕ → ℕ) (stages : ℕ) :
    fits (makePlan m budget stages) m budget = true := by
  induction stages with
  | zero => exact fits_nil _ _
  | succ j ih =>
    rw [makePlan]
    split
    · rcases extend_spec m budget (makePlan m budget j) with ⟨e,_⟩|⟨_,e,_,_,hf,_⟩
      · rw [e]
        exact ih
      · rw [e]
        exact hf
    · exact ih

/-- Every planned look is no earlier than the preceding one. -/
theorem makePlan_sorted (m : ℕ) (budget : ℕ → ℕ) (stages : ℕ) :
    (makePlan m budget stages).Pairwise (· ≤ ·) := by
  induction stages with
  | zero => exact List.Pairwise.nil
  | succ j ih =>
    rw [makePlan]
    split
    · rcases extend_spec m budget (makePlan m budget j) with ⟨e,_⟩|⟨n,e,hlo,_,_,_⟩
      · rw [e]
        exact ih
      · rw [e,List.pairwise_append]
        refine ⟨ih,by simp,?_⟩
        intro i hi k hk
        have he : k = n := by simpa using hk
        subst k
        exact le_trans (List.le_max?_getD_of_mem hi) ((le_max_right _ _).trans hlo)
    · exact ih

/-- Inspect a single draw at a time. No remaining threshold means an
immediate abstention. Reaching the current threshold means an immediate
pass, with no test of unobserved entries. -/
def onlineFrom (s : List ℕ) (n h : ℕ) (w : List Bool) : Bool :=
  match s[h]? with
  | none => false
  | some t =>
    if t ≤ n then true
    else match w with
      | [] => false
      | b :: ws => onlineFrom s (n+1) (h + if b then 1 else 0) ws

def online (s : List ℕ) (w : List Bool) := onlineFrom s 0 0 w

theorem onlineFrom_iff (s : List ℕ) (n h : ℕ) (w : List Bool) :
    onlineFrom s n h w = true ↔ ∃ i ≤ w.length, ∃ t : ℕ,
      s[h+(w.take i).count true]? = some t ∧ t ≤ n+i := by
  induction w generalizing n h with
  | nil =>
    rw [onlineFrom]
    cases e : s[h]? <;> simp [e]
  | cons b w ih =>
    rw [onlineFrom]
    cases e : s[h]? with
    | none =>
      constructor
      · simp
      · rintro ⟨i,_,t,he,_⟩
        have hlt := (List.getElem?_eq_some_iff.mp he).choose
        have hle := List.getElem?_eq_none_iff.mp e
        omega
    | some t =>
      by_cases ht : t ≤ n
      · constructor
        · intro _
          exact ⟨0, Nat.zero_le _, t, by simpa using e, ht⟩
        · intro _
          simp [ht]
      simp only [if_neg ht,ih]
      constructor
      · rintro ⟨i,hi,k,he,hk⟩
        refine ⟨i+1,by simp [hi],k,?_,by omega⟩
        cases b <;> simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
      · rintro ⟨i,hi,k,he,hk⟩
        cases i with
        | zero =>
          have htk : t=k := by simpa [e] using he
          omega
        | succ i =>
          refine ⟨i, by simpa using hi,k,?_,by omega⟩
          cases b <;> simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- Even for an unsorted proposal the live test can only accept a
subset of the words allowed by the checked crossing-event calculation. -/
theorem online_implies (s : List ℕ) (w : List Bool) :
    online s w = true → hit s w = true := by
  rw [online, onlineFrom_iff, hit_iff]
  simp only [Nat.zero_add]
  rintro ⟨i,hi,t,he,ht⟩
  refine ⟨_,t,he,ht.trans hi,?_⟩
  have eq := congrArg (List.count true) (List.take_append_drop t (w.take i))
  rw [List.count_append, List.take_take, Nat.min_eq_left ht] at eq
  omega

theorem fits_online (s : List ℕ) (m : ℕ) (budget : ℕ → ℕ)
    (hf : fits s m budget = true) :
    ∀ h ≤ m, (accepted m h (online s)).card ≤ budget h := by
  intro h hh
  apply le_trans _ ((fits_iff ..).mp hf h hh)
  apply Finset.card_le_card
  intro w hw
  rw [accepted, Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, online_implies _ _ hw.2⟩

theorem checkedPlan_online (proposal : List ℕ) (m : ℕ) (budget : ℕ → ℕ) :
    ∀ h ≤ m, (accepted m h (online (checkedPlan proposal m budget))).card ≤ budget h :=
  fits_online _ _ _ (checkedPlan_fits ..)

/-- For a sorted schedule the live decision and the simultaneous set of
all crossing events agree for every prefix, including an empty prefix. -/
theorem online_eq_hit (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) : online s = hit s := by
  funext w
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact online_implies _ _
  · rw [online,onlineFrom_iff,hit_iff]
    simp only [Nat.zero_add]
    rintro ⟨j,n,he,hn,hj⟩
    obtain ⟨hl,hv⟩ := List.getElem?_eq_some_iff.mp he
    have hlt := lt_of_le_of_lt hj hl
    refine ⟨n,hn,s[(w.take n).count true],List.getElem?_eq_getElem hlt,?_⟩
    rcases hj.eq_or_lt with h|h
    · simpa [h] using hv.le
    · exact ((List.pairwise_iff_getElem.mp hs) _ _ hlt hl h).trans hv.le

theorem makePlan_online (m : ℕ) (budget : ℕ → ℕ) (stages : ℕ) :
    ∀ h ≤ m, (accepted m h (online (makePlan m budget stages))).card ≤ budget h := by
  rw [online_eq_hit _ (makePlan_sorted m budget stages)]
  exact (fits_iff ..).mp (makePlan_fits ..)

private theorem census_fit (m : ℕ) (budget : ℕ → ℕ) (hb : 1 ≤ budget 0) :
    fits [m] m budget = true := by
  rw [fits_iff]
  intro h _
  cases h with
  | zero =>
    apply le_trans _ hb
    have hc : (accepted m 0 (hit [m])).card ≤ (words m 0).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa [card_words] using hc
  | succ h =>
    have hempty : accepted m (h+1) (hit [m]) = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro w hw
      obtain ⟨hm,hpass⟩ := Finset.mem_filter.mp hw
      obtain ⟨hl,hc⟩ := (mem_words ..).mp hm
      have hv := (hit_extra [] m w).mp hpass
      rw [List.take_of_length_le hl.le,hc] at hv
      simp [hit] at hv
    simp [hempty]

private theorem plan_clean_hit (m : ℕ) (budget : ℕ → ℕ) (k : ℕ)
    (hb : 1 ≤ budget 0) :
    hit (makePlan m budget (k+1)) (List.replicate m false) = true := by
  induction k with
  | zero =>
    rw [makePlan, makePlan, List.length_nil, if_pos rfl]
    rcases extend_spec m budget [] with ⟨_,hn⟩|⟨n,e,_,hm,_⟩
    · exact False.elim (hn m (by simp [start]) le_rfl (census_fit _ _ hb))
    · rw [e,hit_extra]
      exact Or.inr ⟨by simpa using hm, by simp [List.count_replicate]⟩
  | succ k ih =>
    rw [makePlan]
    split
    · rcases extend_spec m budget (makePlan m budget (k+1)) with ⟨e,_⟩|⟨_,e,_⟩
      · rw [e]
        exact ih
      · rw [e,hit_extra]
        exact Or.inl ih
    · exact ih

/-- With at least one potential stage, a completely clean manifest passes
exactly when its sole order is allowed by the full-information budget. -/
theorem makePlan_clean (m : ℕ) (budget : ℕ → ℕ) (k : ℕ) :
    online (makePlan m budget (k+1)) (List.replicate m false) = true ↔ 1 ≤ budget 0 := by
  constructor
  · intro h
    apply le_trans _ (makePlan_online m budget (k+1) 0 (Nat.zero_le _))
    apply Finset.card_pos.mpr
    exact ⟨List.replicate m false,Finset.mem_filter.mpr
      ⟨(mem_words ..).mpr (by simp [List.count_replicate]),h⟩⟩
  · intro hb
    rw [online_eq_hit _ (makePlan_sorted ..)]
    exact plan_clean_hit _ _ _ hb

#print axioms makePlan_clean
#print axioms checkedPlan_online
#print axioms makePlan_sorted
#print axioms online_eq_hit
#print axioms makePlan_online
#print axioms checkedPlan_fits
#print axioms fits_delay
#print axioms extend_spec
#print axioms makePlan_fits
end TQM.Stages
