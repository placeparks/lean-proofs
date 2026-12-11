import Std

/-!
A deterministic counting proof of the 64-column window lemma.
The total below is a sum over [0,n). All costs are integer-valued.
-/

namespace Window

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem mono {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Int.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem congrSum {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    total n f = total n g :=
  Int.le_antisymm (mono fun i hi => by rw [h i hi]; exact Int.le_refl _) (mono fun i hi => by rw [h i hi]; exact Int.le_refl _)

theorem constSum (n : Nat) (a : Int) : total n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; simp [Int.add_mul]

theorem distribute (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, total]; omega

theorem factor (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Int.mul_add]

theorem delta (n j : Nat) (a : Int) (hj : j < n) :
    total n (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : n = j
    · have h : total n (fun i => if i = j then a else 0) = total n (fun _ => 0) :=
        congrSum fun i hi => ite_eq_right (by omega)
      rw [h, constSum, ite_eq_left e]
      simp
    · rw [ih (by omega), ite_eq_right e, Int.add_zero]

theorem transpose (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) =
      total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, constSum]
  | succ n ih =>
    rw [total, ih]
    simp only [total, distribute]

theorem splitSum (m n : Nat) (f : Nat → Int) :
    total (m+n) f = total m f + total n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [← Nat.add_assoc, total, ih, total]; omega

theorem stride (m n : Nat) (f : Nat → Int) :
    total (m*n) f = total m (fun i => total n (fun j => f (m*j+i))) := by
  induction n with
  | zero => simp [total, constSum]
  | succ n ih =>
    rw [Nat.mul_succ, splitSum, ih]
    simp only [total, distribute]

def signed (j : Nat) : Int :=
  if j < 64 then 3^(j+1) else -(3^(j-63))

def table : List Nat :=
  [63, 0, 74, 109, 1, 38, 68, 75, 51, 60, 110, 89, 21, 2, 72, 87,
   39, 56, 82, 69, 41, 30, 76, 99, 27, 52, 118, 113, 61, 58, 80, 111,
   15, 48, 90, 93, 17, 22, 84, 123, 3, 44, 126, 73, 37, 50, 88, 71,
   55, 40, 98, 117, 57, 14, 92, 83, 43, 36, 70, 97, 13, 42, 96, 95,
   31, 32, 106, 77, 33, 6, 100, 107, 19, 28, 78, 121, 53, 34, 104, 119,
   7, 24, 114, 101, 9, 62, 108, 67, 59, 20, 86, 81, 29, 26, 112, 79,
   47, 16, 122, 125, 49, 54, 116, 91, 35, 12, 94, 105, 5, 18, 120, 103,
   23, 8, 66, 85, 25, 46, 124, 115, 11, 4, 102, 65, 45, 10, 64, 127]

def index (i : Nat) := table.getD i 0

def digit (i : Nat) := signed (index i)

theorem alphabet : ∀ i : Fin 128, index i < 128 ∧
    digit i % 256 = 2 * (i.val : Int) + 1 := by
  decide +kernel

theorem digit_mod {i : Nat} (hi : i < 128) :
    digit i % 256 = 2 * (i : Int) + 1 := (alphabet ⟨i,hi⟩).2

-- When b bits remain, z_i = 1152 * (uses of symbol i) - (bits consumed).
-- The next bit is even in 128 of the 256 cases. Each other case adds one
-- use and consumes eight bits. The linear terms in the energy cancel.
def energy (z : Nat → Int) := total 128 (fun i => z i ^ 2)
def evenNext (z : Nat → Int) := fun i => z i - 1
def oddNext (z : Nat → Int) (j : Nat) :=
  fun i => z i - 8 + (if i = j then 1152 else 0)

theorem drift (z : Nat → Int) :
    128 * energy (evenNext z) + total 128 (fun j => energy (oddNext z j))
      ≤ 256 * energy z + 1152 * 160000 := by
  have h (i : Nat) (hi : i < 128) :
      128 * evenNext z i ^ 2 + total 128 (fun j => oddNext z j i ^ 2) ≤
      256 * z i ^ 2 + 1440000 := by
    have e : total 128 (fun j => oddNext z j i ^ 2) =
        total 128 (fun j => (z i - 8)^2 +
          (if j = i then 2304 * z i + 1308672 else 0)) := by
      apply congrSum
      intro j _
      unfold oddNext
      by_cases hij : i = j
      · subst j; simp only [ite_true]; grind
      · simp [hij, Ne.symm hij]
    rw [e, distribute, delta _ _ _ hi, constSum]
    unfold evenNext
    grind
  unfold energy
  rw [transpose 128 128 (fun j i => oddNext z j i ^ 2)]
  have hh := mono h
  rw [distribute, factor, distribute, factor, constSum] at hh
  exact hh

def weight : List Nat → Int
  | [] => 0
  | p :: ps => 2^p + weight ps

def value (f : Nat → List Nat) := total 128 (fun i => digit i * weight (f i))

-- With b bits remaining, z_i + 1152 * length_i ≤ b + 2176*t.
-- At the root this is exactly length_i ≤ 257*t.
def Fits (t b : Nat) (z : Nat → Int) (x : Int) : Prop :=
  ∃ f : Nat → List Nat,
    (∀ i < 128, (∀ p ∈ f i, p < b) ∧
      z i + 1152 * ((f i).length : Int) ≤ (b : Int) + 2176 * t) ∧
    ∃ c : Int, x = value f + 2^b * c

def push (s j : Nat) (f : Nat → List Nat) (i : Nat) :=
  let shifted := (f i).map (fun p => s+p)
  if i = j then 0 :: shifted else shifted

theorem shift_weight (s : Nat) (l : List Nat) :
    weight (l.map (fun p => s+p)) = 2^s * weight l := by
  induction l with
  | nil => simp [weight]
  | cons p l ih =>
    simp only [List.map_cons, weight, ih, Int.pow_add, Int.mul_add]

theorem push_value (s j : Nat) (f : Nat → List Nat) :
    value (push s j f) = (if j < 128 then digit j else 0) + 2^s * value f := by
  have h : total 128 (fun i => if i = j then digit j else 0) =
      (if j < 128 then digit j else 0) := by
    by_cases hj : j < 128
    · rw [ite_eq_left hj, delta _ j _ hj]
    · rw [ite_eq_right hj]
      calc
        _ = total 128 (fun _ => 0) := congrSum fun i hi => ite_eq_right (by omega)
        _ = 0 := by rw [constSum, Int.mul_zero]
  unfold value
  rw [← h, ← factor, ← distribute]
  apply congrSum
  intro i _
  by_cases he : i = j
  · subst i; simp only [push, ite_true, weight, shift_weight]; grind
  · simp only [push, ite_eq_right he, shift_weight]; grind

theorem lift_fit {t b s j : Nat} {z z' : Nat → Int} {x : Int}
    (hs : 0 < s) (hf : Fits t b z' x)
    (hz : ∀ i < 128, z i - s + (if i = j then 1152 else 0) ≤ z' i) :
    Fits t (b+s) z ((if j < 128 then digit j else 0) + 2^s * x) := by
  obtain ⟨f,hf,c,hc⟩ := hf
  refine ⟨push s j f, ?_, c, ?_⟩
  · intro i hi
    obtain ⟨hp,hl⟩ := hf i hi
    have h := hz i hi
    constructor
    · intro p hm
      by_cases he : i = j
      · simp only [push, ite_eq_left he, List.mem_cons, List.mem_map] at hm
        rcases hm with rfl | ⟨a,ha,rfl⟩
        · omega
        · have := hp a ha
          omega
      · simp only [push, ite_eq_right he, List.mem_map] at hm
        obtain ⟨a,ha,rfl⟩ := hm
        have := hp a ha
        omega
    · by_cases he : i = j
      · simp only [push, ite_eq_left he, List.length_cons, List.length_map] at *
        omega
      · simp only [push, ite_eq_right he, List.length_map] at *
        omega
  · rw [push_value, hc, Int.pow_add]; grind

theorem even_fit {t b : Nat} {z : Nat → Int} {x : Int}
    (h : Fits t b (evenNext z) x) : Fits t (b+1) z (2*x) := by
  have r := lift_fit (s := 1) (j := 128) (z := z) (by decide) h (by
    intro i hi
    simp [show i ≠ 128 by omega, evenNext])
  simpa using r

theorem odd_fit {t b j : Nat} {z : Nat → Int} {x : Int} (hj : j < 128)
    (h : Fits t b (oddNext z j) x) : Fits t (b+8) z (digit j + 256*x) := by
  have r := lift_fit (s := 8) (j := j) (z := z) (by decide) h (by
    intro i _
    simp [oddNext])
  simpa [hj] using r

theorem small_fit {t b : Nat} {z : Nat → Int}
    (hz : ∀ i < 128, z i + 1152 * b ≤ (b : Int) + 2176 * t) (x : Int) :
    Fits t b z x := by
  induction b generalizing z x with
  | zero =>
    refine ⟨fun _ => [], fun i hi => ?_, x, ?_⟩
    · simpa using hz i hi
    · simp [value, weight, constSum]
  | succ b ih =>
    let z' := fun i => z i + 1151
    have hh : ∀ i < 128, z' i + 1152 * b ≤ (b : Int) + 2176 * t := by
      intro i hi
      have := hz i hi
      unfold z'
      omega
    have go (j : Nat) : Fits t (b+1) z
        ((if j < 128 then digit j else 0) + 2 * ((x - (if j < 128 then digit j else 0))/2)) := by
      have r := lift_fit (s := 1) (j := j) (z := z) (by decide)
        (ih hh ((x - (if j < 128 then digit j else 0))/2)) (by
          intro i _
          unfold z'
          split <;> omega)
      simpa using r
    by_cases h : x % 2 = 0
    · have r := go 128
      simp only [ite_eq_right (by decide : ¬ 128 < 128)] at r
      rw [show 0 + 2 * ((x-0)/2) = x by omega] at r
      exact r
    · have r := go 0
      simp only [ite_eq_left (by decide : 0 < 128)] at r
      have he := digit_mod (i := 0) (by decide)
      rw [show digit 0 + 2 * ((x-digit 0)/2) = x by omega] at r
      exact r

open Classical in
noncomputable def miss (t b : Nat) (z : Nat → Int) (x : Int) : Int :=
  if Fits t b z x then 0 else 1

theorem miss_le {t b c : Nat} {z z' : Nat → Int} {x y : Int}
    (h : Fits t b z x → Fits t c z' y) :
    miss t c z' y ≤ miss t b z x := by
  unfold miss
  split <;> split <;> first | omega | contradiction | grind

theorem periodic (t b : Nat) (z : Nat → Int) (x : Int) :
    miss t b z (x+(2^b : Nat)) = miss t b z x := by
  rw [Int.natCast_pow]
  apply Int.le_antisymm
  · apply miss_le
    rintro ⟨f,hf,c,hc⟩
    exact ⟨f,hf,c+1,by rw [hc]; grind⟩
  · apply miss_le
    rintro ⟨f,hf,c,hc⟩
    exact ⟨f,hf,c-1,by grind⟩

theorem rotate (n : Nat) (f : Int → Int) (h : ∀ x, f (x+n) = f x) (a : Int) :
    total n (fun j => f (a+j)) = total n (fun j => f j) := by
  let F := fun x : Int => total n (fun j => f (x+j))
  have step (x : Int) : F (x+1) = F x := by
    have he := splitSum 1 n (fun j => f (x+j))
    rw [Nat.add_comm, total, h, total, total] at he
    have hh : total n (fun i => f (x+((1+i : Nat) : Int))) = F (x+1) := by
      apply congrSum
      intro i _
      congr 1; omega
    rw [hh] at he
    unfold F at *
    simp only [Int.natCast_zero, Int.add_zero, Int.zero_add] at he
    omega
  have eq : F a = F 0 := by
    cases a with
    | ofNat m =>
      change F (m : Int) = F 0
      induction m with
      | zero => rfl
      | succ m ih => rw [Int.natCast_succ, step, ih]
    | negSucc m =>
      induction m with
      | zero => exact (step (-1)).symm
      | succ m ih =>
        rw [← step (Int.negSucc (m+1)), show Int.negSucc (m+1)+1 = Int.negSucc m by omega, ih]
  simpa [F] using eq

noncomputable def failures (t b : Nat) (z : Nat → Int) : Int :=
  total (2^b) (fun i => miss t b z i)

theorem energy_one (z : Nat → Int) {i : Nat} (hi : i < 128) :
    z i ^ 2 ≤ energy z := by
  rw [← delta 128 i (z i ^ 2) hi]
  apply mono
  intro j _
  split
  · subst j; exact Int.le_refl _
  · exact Int.sq_nonneg _

theorem small_bound {t b : Nat} (ht : 64 ≤ t) (hb : b < 8) (z : Nat → Int) :
    (2048*(t : Int))^2 * failures t b z ≤ (2:Int)^b * (energy z + 160000*b) := by
  unfold failures
  rw [← factor, ← show ((2^b : Nat) : Int) = (2:Int)^b by rw [Int.natCast_pow]; rfl, ← constSum]
  apply mono
  intro i _
  have he := energy_one z (i := 0) (by decide)
  have hn := Int.sq_nonneg (z 0)
  unfold miss
  split
  · rw [Int.mul_zero]; omega
  · rename_i h
    rw [Int.mul_one]
    by_cases hh : (2048*(t : Int))^2 ≤ energy z
    · omega
    exfalso
    apply h
    apply small_fit
    intro j hj
    have hj' := energy_one z hj
    by_cases h' : 2048*(t : Int) ≤ z j
    · have hm := Int.mul_self_le_mul_self (by omega) h'
      rw [Int.pow_succ, Int.pow_one] at hj' hh
      omega
    omega

-- Split the even residues into one half-sized problem and the odd
-- residues into 128 translated problems of 1/256 the original size.
theorem split_failures (t b : Nat) (z : Nat → Int) :
    failures t (b+8) z ≤ failures t (b+7) (evenNext z) +
      total 128 (fun j => failures t b (oddNext z j)) := by
  let f := fun i : Nat => miss t (b+8) z i
  have he : total (2^(b+7)) (fun i => f (2*i)) ≤ failures t (b+7) (evenNext z) := by
    apply mono
    intro i _
    unfold f
    rw [Int.natCast_mul]
    exact miss_le even_fit
  have ho : total (2^(b+7)) (fun i => f (2*i+1)) ≤
      total 128 (fun j => failures t b (oddNext z j)) := by
    rw [show (2:Nat)^(b+7) = 128 * 2^b by rw [Nat.pow_add, Nat.mul_comm], stride]
    apply mono
    intro j hj
    let a : Int := -(digit j / 256)
    unfold failures
    rw [← rotate _ _ (periodic t b (oddNext z j)) a]
    apply mono
    intro i _
    unfold f
    have hd := digit_mod hj
    have h : ((2*(128*i+j)+1 : Nat) : Int) = digit j + 256 * (a+i) := by
      unfold a
      omega
    rw [h]
    exact miss_le (odd_fit hj)
  change total (2^(b+8)) f ≤ _
  rw [show (2:Nat)^(b+8) = 2 * 2^(b+7) by rw [Nat.pow_succ, Nat.mul_comm], stride,
    total, total, total, Int.zero_add]
  exact Int.add_le_add he ho

-- The weighted number of failures is bounded by the initial energy
-- plus a fixed cost per bit, times the total number of residue classes.
theorem mass_bound {t : Nat} (ht : 64 ≤ t) (n : Nat) (z : Nat → Int) :
    (2048*(t : Int))^2 * failures t n z ≤ (2:Int)^n * (energy z + 160000*n) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    by_cases hn : n < 8
    · exact small_bound ht hn z
    obtain ⟨b,rfl⟩ : ∃ b : Nat, n = b+8 := ⟨n-8, by omega⟩
    have even := ih (b+7) (by omega) (evenNext z)
    have odd := mono (n := 128) (fun j _ => ih b (by omega) (oddNext z j))
    rw [factor, factor, distribute, constSum] at odd
    have bound := Int.mul_le_mul_of_nonneg_left (split_failures t b z)
      (Int.sq_nonneg (2048*(t : Int)))
    rw [Int.mul_add] at bound
    apply Int.le_trans (Int.le_trans bound (Int.add_le_add even odd))
    rw [Int.pow_add 2 b 7, Int.pow_add 2 b 8, Int.mul_assoc, ← Int.mul_add, Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.pow_nonneg (by decide))
    have h := drift z
    omega

theorem failures_bound {t : Nat} (ht : 64 ≤ t) :
    (t : Int) * failures t (293888*t) (fun _ => 0) ≤ 11211 * (2:Int)^(293888*t) := by
  have hm := mass_bound ht (293888*t) (fun _ => 0)
  have hz : energy (fun _ => 0) = 0 := by
    unfold energy
    rw [constSum]
    decide
  rw [hz, Int.natCast_mul] at hm
  have h := Int.pow_nonneg (m := 293888*t) (by decide : (0:Int) ≤ 2)
  have ht' : (0:Int) < t := by omega
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (by decide : (0:Int) < 4194304) ht')
  have hn := Int.mul_nonneg (by omega : 0 ≤ (t:Int)) h
  grind

def reverseIndex (j : Nat) := (signed j % 256).toNat / 2

theorem inverse (i : Nat) (hi : i < 128) : reverseIndex (index i) = i := by
  have h := digit_mod hi
  unfold digit at h
  unfold reverseIndex
  omega

theorem right_inverse (j : Nat) (hj : j < 128) : index (reverseIndex j) = j := by
  have h : ∀ k : Fin 128, index (reverseIndex k) = k.val := by decide +kernel
  exact h ⟨j,hj⟩

theorem rev_lt (j : Nat) : reverseIndex j < 128 := by
  unfold reverseIndex
  omega

theorem reorder (g : Nat → Int) :
    total 128 g = total 128 (fun j => g (reverseIndex j)) := by
  let a := fun i j => if j = index i then g i else 0
  calc
    _ = total 128 (fun i => total 128 (a i)) := by
      apply congrSum
      intro i hi
      exact (delta _ _ _ (alphabet ⟨i,hi⟩).1).symm
    _ = total 128 (fun j => total 128 (fun i => a i j)) := transpose _ _ a
    _ = _ := by
      apply congrSum
      intro j hj
      rw [← delta 128 (reverseIndex j) (g (reverseIndex j)) (rev_lt j)]
      apply congrSum
      intro i hi
      unfold a
      by_cases h : i = reverseIndex j
      · rw [h, right_inverse j hj, ite_eq_left rfl, ite_eq_left rfl]
      · have h' : j ≠ index i := by
          intro e
          exact h (by rw [e, inverse i hi])
        rw [ite_eq_right h, ite_eq_right h']

theorem columns (f : Nat → List Nat) :
    value f = total 64 (fun j => (3:Int)^(j+1) *
      (weight (f (reverseIndex j)) - weight (f (reverseIndex (64+j))))) := by
  unfold value
  rw [reorder, show 128 = 64+64 by decide, splitSum, ← distribute]
  apply congrSum
  intro j hj
  unfold digit
  rw [right_inverse j (by omega), right_inverse (64+j) (by omega)]
  unfold signed
  rw [ite_eq_left hj, ite_eq_right (by omega : ¬64+j<64), show 64+j-63 = j+1 by omega]
  grind

theorem padding (n k : Nat) (hk : k ≤ n) :
    ∃ a : List Nat, a.length = k+1 ∧ (∀ p ∈ a, p ≤ n) ∧ weight a = 2^n := by
  induction k generalizing n with
  | zero => exact ⟨[n], by simp, by simp, by simp [weight]⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ha,hp,hw⟩ := ih n (by omega)
      refine ⟨n :: a, by simp [ha], ?_, ?_⟩
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | h
        · omega
        · have := hp p h
          omega
      · rw [weight, hw, Int.pow_succ]; omega

theorem weight_append (a b : List Nat) : weight (a ++ b) = weight a + weight b := by
  induction a with
  | nil => simp [weight]
  | cons i a ih => simp [weight, ih, Int.add_assoc]

theorem pad {b w : Nat} (hw : w < b) (a : List Nat)
    (ha : a.length ≤ w) (hp : ∀ p ∈ a, p < b) :
    ∃ r : List Nat, r.length = w+1 ∧ (∀ p ∈ r, p < b) ∧
      weight r = weight a + 2^(b-1) := by
  obtain ⟨c,hc,hp',hv⟩ := padding (b-1) (w-a.length) (by omega)
  refine ⟨a ++ c, ?_, ?_, by rw [weight_append, hv]⟩
  · rw [List.length_append, hc]; omega
  · intro p hm
    rcases List.mem_append.mp hm with h | h
    · exact hp p h
    · have := hp' p h
      omega

/-- Exact signed-power representation, with the same number of rows on both sides.
The column numbered j here carries 3^(j+1), so the first column carries 3. -/
def Represented (t : Nat) (x : Int) : Prop :=
  ∃ p r : Nat → List Nat,
    (∀ j < 64, (p j).length = 257*t+1 ∧ (r j).length = 257*t+1 ∧
      (∀ a ∈ p j, a < 293888*t) ∧ (∀ a ∈ r j, a < 293888*t)) ∧
    ∃ c : Int, x = total 64 (fun j => (3:Int)^(j+1) * (weight (p j) - weight (r j))) +
      2^(293888*t) * c

theorem represented_of_fits {t : Nat} (ht : 64 ≤ t) {x : Int}
    (h : Fits t (293888*t) (fun _ => 0) x) : Represented t x := by
  obtain ⟨f,hf,c,hc⟩ := h
  have hh (j : Nat) : ∃ r : List Nat, r.length = 257*t+1 ∧
      (∀ a ∈ r, a < 293888*t) ∧
      weight r = weight (f (reverseIndex j)) + 2^(293888*t-1) := by
    obtain ⟨hp,hl⟩ := hf (reverseIndex j) (rev_lt j)
    simp only [Int.zero_add] at hl
    exact pad (by omega) _ (by omega) hp
  let g : Nat → List Nat := fun j => Classical.choose (hh j)
  have hg (j : Nat) : (g j).length = 257*t+1 ∧
      (∀ a ∈ g j, a < 293888*t) ∧
      weight (g j) = weight (f (reverseIndex j)) + 2^(293888*t-1) :=
    Classical.choose_spec (hh j)
  refine ⟨g, fun j => g (64+j), fun j _ =>
    ⟨(hg j).1,(hg (64+j)).1,(hg j).2.1,(hg (64+j)).2.1⟩, c, ?_⟩
  rw [hc, columns]
  apply congrArg (fun y => y + 2^(293888*t)*c)
  apply congrSum
  intro j _
  rw [(hg j).2.2, (hg (64+j)).2.2]
  grind

open Classical in
noncomputable def excluded (t : Nat) (x : Int) : Int :=
  if Represented t x then 0 else 1

/-- A direct finite count, valid for every t ≥ 64. The fraction of residues
without a representation is at most 11211/t. -/
theorem window {t : Nat} (ht : 64 ≤ t) :
    (t : Int) * total (2^(293888*t)) (fun i => excluded t i) ≤
      11211 * (2:Int)^(293888*t) := by
  apply Int.le_trans _ (failures_bound ht)
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  apply mono
  intro i _
  unfold excluded miss
  have h := represented_of_fits (x := i) ht
  split <;> split <;> first | omega | grind

#print axioms window
end Window
