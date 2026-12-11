import Pack

/-!
Diagonal placement of the middle 64 exponents in pairs of inverse blocks.
The indices of the bundles, rows and columns all start at zero.
-/
namespace Window

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev Grid := Nat → Nat → List Nat

theorem unpack {t d : Nat} {x : Int} (h : Packed t d x) :
    ∃ (p r : Grid) (c : Int), (∀ i < d, rowsOK t (p i) (r i)) ∧
      x = total d (fun i => (2:Int)^(293888*t*i) * word (p i) (r i)) +
        2^(293888*t*d)*c := by
  induction d generalizing x with
  | zero => exact ⟨fun _ _ => [],fun _ _ => [],x,by simp,by simp [total]⟩
  | succ d ih =>
    rw [Packed] at h
    obtain ⟨a,b,y,hab,e,hy⟩ := h
    obtain ⟨p,r,c,hpr,ey⟩ := ih hy
    let P : Grid := fun i => if i = 0 then a else p (i-1)
    let R : Grid := fun i => if i = 0 then b else r (i-1)
    refine ⟨P,R,c,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hab
      | succ i => exact hpr i (by omega)
    · rw [Nat.add_comm d 1, splitSum]
      have hh : total d (fun i => (2:Int)^(293888*t*(1+i)) * word (P (1+i)) (R (1+i))) =
          2^(293888*t) * total d (fun i => (2:Int)^(293888*t*i) * word (p i) (r i)) := by
        rw [← factor]
        apply congrSum
        intro i _
        rw [Nat.mul_add, Nat.mul_one, Int.pow_add, Int.mul_assoc, Nat.add_comm 1 i]
        rfl
      rw [hh, total, total, Nat.mul_add, Nat.mul_one, Int.pow_add, e, ey]
      simp only [P, R, ite_eq_left rfl, Nat.mul_zero, Int.pow_zero]
      grind

def place (B d a j v : Nat) : Nat :=
  if a < j then 64+a-j
  else if a < j+d then 64+B*(a-j)+v
  else 64+B*d+(a-j-d)

theorem bounds {B d a j v : Nat} (ha : a < d+63) (hj : j < 64)
    (hv : j ≤ a → a < j+d → v < B) :
    0 < place B d a j v ∧ place B d a j v ≤ B*d+126 := by
  unfold place
  split
  · omega
  · split
    · have hh := Nat.mul_le_mul_left B (by omega : a-j+1 ≤ d)
      rw [Nat.mul_succ] at hh
      have := hv (by omega) (by omega)
      omega
    · omega

theorem descending {B d a j v w : Nat} (hj : j+1 < 64)
    (hw : j+1 ≤ a → a < j+1+d → w < B) :
    place B d a (j+1) w < place B d a j v := by
  unfold place
  by_cases h : a < j+1
  · rw [ite_eq_left h]
    split
    · omega
    · split <;> omega
  rw [ite_eq_right h, ite_eq_right (by omega : ¬ a < j)]
  by_cases h' : a < j+1+d
  · have he := hw (by omega) h'
    rw [ite_eq_left h']
    have hm : B*(a-j) = B*(a-(j+1))+B := by
      rw [← Nat.mul_succ, show a-j = (a-(j+1)).succ by omega]
    split
    · omega
    · rw [show a-j = d by omega] at hm
      omega
  · rw [ite_eq_right h', ite_eq_right (by omega : ¬a < j+d)]
    omega

def weave (t d : Nat) (p : Grid) (a l j : Nat) : Nat :=
  place (293888*t) d a j ((p (a-j) j).getD l 0)

def Ordered (t d : Nat) (u : Nat → Nat → Nat → Nat) : Prop :=
  ∀ a < d+63, ∀ l < 257*t+1, ∀ j < 64,
    (0 < u a l j ∧ u a l j ≤ 293888*t*d+126) ∧
    (j+1 < 64 → u a l (j+1) < u a l j)

theorem ordered {t d : Nat} {p : Grid}
    (h : ∀ i < d, ∀ j < 64, (p i j).length = 257*t+1 ∧ ∀ v ∈ p i j, v < 293888*t) :
    Ordered t d (weave t d p) := by
  intro a ha l hl j hj
  have hh (k : Nat) (hk : k < 64) (h₁ : k ≤ a) (h₂ : a < k+d) :
      (p (a-k) k).getD l 0 < 293888*t := by
    obtain ⟨hn,hv⟩ := h (a-k) (by omega) k hk
    have he : l < (p (a-k) k).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
    exact hv _ (List.getElem_mem he)
  exact ⟨bounds ha hj (hh j hj),fun hj' => descending hj' (hh _ hj')⟩

theorem sum_powers (p : List Nat) :
    total p.length (fun l => (2:Int)^(p.getD l 0)) = weight p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rw [List.length_cons, Nat.add_comm, splitSum, weight]
    have hh : total p.length (fun i => (2:Int)^((v::p).getD (1+i) 0)) = weight p := by
      rw [← ih]
      apply congrSum
      intro i _
      rw [Nat.add_comm]
      rfl
    rw [hh, total, total, Int.zero_add]
    rfl

abbrev Slots := Nat → Nat → Nat → Nat

def term (u v : Slots) (a l j : Nat) : Int :=
  3^(j+1) * ((2:Int)^u a l j - (2:Int)^v a l j)

theorem dummy (p r : Grid) (t d a l j : Nat) (h : a < j ∨ j+d ≤ a) :
    term (weave t d p) (weave t d r) a l j = 0 := by
  have he : weave t d p a l j = weave t d r a l j := by
    unfold weave place
    split
    · rfl
    · simp only [ite_eq_right (by omega : ¬ a < j+d)]
  unfold term
  rw [he,Int.sub_self,Int.mul_zero]

theorem minus (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, total]; omega

theorem real_window {t d i j : Nat} {p r : Grid}
    (h : rowsOK t (p i) (r i)) (hi : i < d) (hj : j < 64) :
    total (257*t+1) (fun l => term (weave t d p) (weave t d r) (j+i) l j) =
      (2:Int)^64 * (2:Int)^(293888*t*i) *
        ((3:Int)^(j+1) * (weight (p i j) - weight (r i j))) := by
  have lift (f : Grid) (hl : (f i j).length = 257*t+1) :
      total (257*t+1) (fun l => (2:Int)^weave t d f (j+i) l j) =
        (2:Int)^64 * (2:Int)^(293888*t*i) * weight (f i j) := by
    rw [← sum_powers, hl, ← factor]
    apply congrSum
    intro l _
    unfold weave place
    rw [ite_eq_right (by omega : ¬j+i < j),ite_eq_left (by omega : j+i < j+d),
      Nat.add_sub_cancel_left, Int.pow_add, Int.pow_add]
  obtain ⟨hp,hr,_⟩ := h j hj
  unfold term
  rw [factor, minus, lift p hp, lift r hr]
  grind

theorem column {t d : Nat} {p r : Grid} (h : ∀ i < d, rowsOK t (p i) (r i))
    (j : Nat) (hj : j < 64) :
    total (d+63) (fun a => total (257*t+1) (fun l =>
      term (weave t d p) (weave t d r) a l j)) =
    total d (fun i => (2:Int)^64 * (2:Int)^(293888*t*i) *
        ((3:Int)^(j+1) * (weight (p i j) - weight (r i j)))) := by
  let f := fun a => total (257*t+1) (fun l => term (weave t d p) (weave t d r) a l j)
  have zero (a : Nat) (ha : a < j ∨ j+d ≤ a) : f a = 0 := by
    unfold f
    rw [congrSum (g := fun _ => 0) (fun l _ => dummy p r t d a l j ha),constSum,Int.mul_zero]
  have lo : total j f = 0 := by
    rw [congrSum (g := fun _ => 0) (fun a ha => zero a (.inl ha)),constSum,Int.mul_zero]
  have up : total (63-j) (fun a => f (j+d+a)) = 0 := by
    rw [congrSum (g := fun _ => 0) (fun a _ => zero (j+d+a) (by omega)),constSum,Int.mul_zero]
  change total (d+63) f = _
  rw [show d+63 = j+d+(63-j) by omega,splitSum,up,Int.add_zero,splitSum,lo,Int.zero_add]
  apply congrSum
  intro i hi
  exact real_window (h i hi) hi hj

def middle (t d : Nat) (u v : Slots) : Int :=
  total (d+63) (fun a => total (257*t+1) (fun l => total 64 (term u v a l)))

theorem diagonal_sum {t d : Nat} {p r : Grid} (h : ∀ i < d, rowsOK t (p i) (r i)) :
    middle t d (weave t d p) (weave t d r) =
      (2:Int)^64 * total d (fun i => (2:Int)^(293888*t*i) * word (p i) (r i)) := by
  let f := term (weave t d p) (weave t d r)
  calc
    _ = total (d+63) (fun a => total 64 (fun j => total (257*t+1) (fun l => f a l j))) :=
      congrSum fun a _ => transpose _ _ (f a)
    _ = total 64 (fun j => total (d+63) (fun a => total (257*t+1) (fun l => f a l j))) :=
      transpose _ _ (fun a j => total (257*t+1) (fun l => f a l j))
    _ = total 64 (fun j => total d (fun i => (2:Int)^64 * (2:Int)^(293888*t*i) *
        ((3:Int)^(j+1) * (weight (p i j) - weight (r i j))))) :=
      congrSum (column h)
    _ = _ := by
      rw [transpose 64 d (fun j i => (2:Int)^64 * (2:Int)^(293888*t*i) *
        ((3:Int)^(j+1) * (weight (p i j) - weight (r i j)))), ← factor]
      apply congrSum
      intro i _
      rw [factor, Int.mul_assoc]
      rfl

/-- For every packed integer, two ordered arrays of actual exponents realize
the desired sum before choosing the leading exponents. -/
theorem weave_packed {t d : Nat} {x : Int} (h : Packed t d x) :
    ∃ (u v : Slots) (c : Int), Ordered t d u ∧ Ordered t d v ∧
      2^64*x = middle t d u v + 2^(293888*t*d+64)*c := by
  obtain ⟨p,r,c,hpr,e⟩ := unpack h
  refine ⟨weave t d p, weave t d r, c, ordered ?_, ordered ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨hl,_,hp,_⟩ := hpr i hi j hj
    exact ⟨hl,hp⟩
  · intro i hi j hj
    obtain ⟨_,hl,_,hp⟩ := hpr i hi j hj
    exact ⟨hl,hp⟩
  · rw [diagonal_sum hpr, e, Int.pow_add]
    grind

def Diagonal (t d : Nat) (x : Int) : Prop :=
  ∃ (u v : Slots) (c : Int), Ordered t d u ∧ Ordered t d v ∧
    2^64 * (3^67*x) = middle t d u v + 2^(293888*t*d+64)*c

open Classical in
noncomputable def failure (t d : Nat) (x : Int) : Int :=
  if Diagonal t d x then 0 else 1

/-- All but at most a fraction 2^(-57) of binary inputs admit the
actual two ordered arrays, with D+63 bundles and 257*t+1 rows each. -/
theorem diagonal_count {t : Nat} (ht : 2^87 ≤ t) :
    2^57 * total (2^(293888*t*65536)) (fun i => failure t 65536 i) ≤
      (2:Int)^(293888*t*65536) := by
  apply Int.le_trans _ (all_windows ht)
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  apply mono
  intro i _
  have h : Packed t 65536 (3^67*i) → Diagonal t 65536 i := fun h => weave_packed h
  unfold failure missing
  split <;> split <;> first | omega | grind

#print axioms weave_packed
#print axioms diagonal_count
end Window
