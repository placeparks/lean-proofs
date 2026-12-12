/-
Copyright 2026 Rahil Banthia, Apache-2.0.
Portions adapted from Level/Route/{Packed,Magnitude,Combine,Carry}.lean.
Modified by Hannan Shoukat with OpenAI Codex assistance for the 66-step
construction, diagonal arrays, and quantitative near coverage.
-/
import Core360
import Project

/-!
# From ordered diagonal arrays to a quantitative difference cover

The previous window count supplies bounded representatives of the desired
classes modulo P. Here we use an abstract leading-power and correction
interface, instantiated by the arithmetic lemmas in Cover360.
-/

namespace Route360
open Finset
open scoped Pointwise
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

private theorem as_sum (n : ℕ) (f : ℕ → ℤ) :
    Window.total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [Window.total]
  | succ n ih => rw [Window.total, sum_range_succ, ih]

-- Keep the ranges and exponent products symbolic during elaboration.
private noncomputable def dCount : ℕ :=
  Classical.choose (show ∃ d : ℕ, d = 65536 from ⟨65536,rfl⟩)

private theorem dCount_eq : dCount = 65536 :=
  Classical.choose_spec (show ∃ d : ℕ, d = 65536 from ⟨65536,rfl⟩)

private noncomputable def blocks (n : ℕ) : Finset (ℕ × ℕ) :=
  range (dCount+63) ×ˢ range (257*w n+1)

private theorem num_blocks (n : ℕ) : (blocks n).card = rows n := by
  rw [blocks,card_product,card_range,card_range,rows,dCount_eq]

private def piece (u : Window.Slots) (i : ℕ × ℕ) (j : ℕ) : ℕ :=
  u i.1 i.2 (j-1)

private theorem piece_sum (n : ℕ) (u v : Window.Slots) :
    (∑ i ∈ blocks n, (tail (piece u i) - tail (piece v i))) =
      Window.middle (w n) dCount u v := by
  unfold blocks Window.middle
  rw [sum_product, as_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [as_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [as_sum, tail, tail, add_sub_add_right_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [piece, Window.term, Nat.add_sub_cancel, mul_sub]

/-- The size estimate uses the extension of the leading position by 65
bits beyond the binary scale of the carry. -/
private theorem entry_bound {L e : ℕ} {a : ℕ → ℕ} (he : e ≤ L)
    (ha : ∀ j < 64, a (j+1) ≤ L) :
    0 ≤ (2 : ℤ)^e + tail a ∧ (2 : ℤ)^e + tail a ≤ 2^(L + 128) := by
  have hs : (∑ j ∈ range 64, (3 : ℤ)^(j+1) * 2^a (j+1)) ≤
      64 * (3^65 * (2 : ℤ)^L) := by
    calc
      _ ≤ ∑ _j ∈ range 64, (3 : ℤ)^65 * 2^L := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : j + 1 ≤ 65))
          (pow_le_pow_right₀ (by norm_num) (ha j hj')) (by positivity) (by positivity)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hx : (2 : ℤ)^e ≤ 2^L := pow_le_pow_right₀ (by norm_num) he
  have hy : (1 : ℤ) ≤ 2^L := one_le_pow₀ (by norm_num)
  unfold tail
  constructor
  · exact add_nonneg (by positivity)
      (add_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
  · rw [pow_add]
    linarith only [hs, hx, hy]

private def Lead (n : ℕ) (z y : ℤ) : Prop :=
  ∀ (b : ℕ → ℕ) (B : ℕ), b 1 ≤ B → 0 < b 64 →
    (∀ j : ℕ, 1 ≤ j → j < 64 → b (j+1) < b j) → B + period < 4*n →
    ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
      base n z y - (2^e + tail b) = Q*v ∧ (v : ZMod (P n)) ∈ shifts n z y

private noncomputable def frozenBits (n : ℕ) := 293888*w n*dCount+63

private theorem bits_eq (n : ℕ) : bits n = frozenBits n := by
  rw [frozenBits,dCount_eq,bits,width]

private noncomputable def cap (n : ℕ) := frozenBits n + 65 + period + 128

private theorem piece_lead {n : ℕ} {z y : ℤ} (hs : Size n) (hl : Lead n z y)
    {u : Window.Slots} (hu : Window.Ordered (w n) dCount u) {i : ℕ × ℕ} (hi : i ∈ blocks n) :
    ∃ e : ℕ, frozenBits n + 1 ≤ e ∧ ∃ v : ℤ,
      base n z y - (2^e + tail (piece u i)) = Q*v ∧
      (v : ZMod (P n)) ∈ shifts n z y ∧
      0 ≤ (2 : ℤ)^e + tail (piece u i) ∧ (2 : ℤ)^e + tail (piece u i) ≤ 2^cap n := by
  have hi' : i.1 < dCount+63 ∧ i.2 < 257*w n+1 := by
    simpa only [blocks, mem_product, mem_range] using hi
  have ho := hu i.1 hi'.1 i.2 hi'.2
  have hb (j : ℕ) (hj : j < 64) : piece u i (j+1) ≤ frozenBits n + 65 := by
    have h := (ho j hj).1.2
    unfold piece frozenBits
    rw [Nat.add_sub_cancel]
    omega
  have hp : 0 < piece u i 64 := (ho 63 (by decide)).1.1
  have hm : ∀ j : ℕ, 1 ≤ j → j < 64 → piece u i (j+1) < piece u i j := by
    rintro (_ | j) hj hj'
    · omega
    exact (ho j (by omega)).2 hj'
  have hB : frozenBits n + 65 + period < 4*n := by
    have h := bits_room hs
    rw [bits_eq] at h
    omega
  obtain ⟨e,he,he',v,hv,hmem⟩ := hl _ _ (hb 0 (by decide)) hp hm hB
  exact ⟨e,by omega,v,hv,hmem,entry_bound he' fun j hj => (hb j hj).trans (Nat.le_add_right _ _)⟩

private theorem pair {n : ℕ} {z y : ℤ} (hs : Size n) (hl : Lead n z y)
    {a b : Window.Slots} (ha : Window.Ordered (w n) dCount a)
    (hb : Window.Ordered (w n) dCount b) {i : ℕ × ℕ} (hi : i ∈ blocks n) :
    ∃ v : ℤ, (v : ZMod (P n)) ∈ shifts n z y - shifts n z y ∧
      |v| ≤ (2 : ℤ)^cap n ∧
      (2 : ℤ)^(frozenBits n + 1) ∣ Q * v - (tail (piece a i) - tail (piece b i)) := by
  obtain ⟨e,he,u,hu,hum,hu₁,hu₂⟩ := piece_lead (i := i) hs hl ha hi
  obtain ⟨f,hf,v,hv,hvm,hv₁,hv₂⟩ := piece_lead (i := i) hs hl hb hi
  refine ⟨v-u, ?_, ?_, ?_⟩
  · rw [Int.cast_sub]
    exact Finset.sub_mem_sub hvm hum
  · calc
      _ ≤ |Q * (v-u)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (by unfold Q; norm_num)
      _ ≤ _ := by
        rw [mul_sub, ← hv, ← hu, sub_sub_sub_cancel_left, abs_le]
        omega
  · rw [mul_sub, ← hv, ← hu, sub_sub_sub_cancel_left,
      show ((2 : ℤ)^e + tail (piece a i)) - (2^f + tail (piece b i)) -
        (tail (piece a i) - tail (piece b i)) = 2^e - 2^f by ring]
    exact dvd_sub (pow_dvd_pow _ he) (pow_dvd_pow _ hf)

private theorem quotient {n : ℕ} {a b : Window.Slots} {x c : ℤ}
    (he : 2^64 * (Q*x) = Window.middle (w n) dCount a b + 2^(frozenBits n+1)*c)
    (v : ℕ × ℕ → ℤ)
    (hv : ∀ i ∈ blocks n, (2 : ℤ)^(frozenBits n+1) ∣ Q * v i - (tail (piece a i) - tail (piece b i))) :
    ∃ u : ℤ, (∑ i ∈ blocks n, v i) - 2^64*x = 2^(frozenBits n+1)*u := by
  have hcop : IsCoprime ((2 : ℤ)^(frozenBits n+1)) Q := by
    unfold Q
    apply IsCoprime.pow
    exact ⟨-1,1,by norm_num⟩
  apply hcop.dvd_of_dvd_mul_left
  have hh := dvd_sum (s := blocks n) (fun i hi => hv i hi)
  rw [sum_sub_distrib, ← mul_sum, piece_sum] at hh
  rw [mul_sub, mul_left_comm Q, he, ← sub_sub]
  exact dvd_sub hh (dvd_mul_right _ _)

private theorem carry_scale {N L r k : ℕ} {X V c : ℤ}
    (hr : (r:ℤ) + 1 ≤ 2^182) (hj : 182 + L < N + k)
    (hx : |X| ≤ (2:ℤ)^L) (hv : |V| ≤ (r:ℤ) * (2:ℤ)^L)
    (hc : V - X = 2^N*c) : |c| < (2:ℤ)^k := by
  have hscale : (2 : ℤ)^182 * 2^L < (2 : ℤ)^N * 2^k := by
    rw [← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) hj
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℤ)^N by positivity)
  calc
    _ = |V-X| := by
      rw [hc,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^N)]
    _ ≤ |V| + |X| := abs_sub _ _
    _ ≤ (r : ℤ)*2^L + 2^L := add_le_add hv hx
    _ = ((r : ℤ)+1)*2^L := by rw [add_mul,one_mul]
    _ ≤ (2:ℤ)^182 * 2^L := mul_le_mul_of_nonneg_right hr (by positivity)
    _ < _ := hscale

private theorem mag_target {x : ℤ} {b L : ℕ} (hx : 0 ≤ x)
    (hx' : x < (2:ℤ)^b) (h : 64+b ≤ L) : |(2:ℤ)^64*x| ≤ (2:ℤ)^L := by
  rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^64*x)]
  apply le_trans (mul_le_mul_of_nonneg_left hx'.le (by positivity : (0:ℤ) ≤ 2^64))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem magnitude {n : ℕ} (hs : Size n) {x c : ℤ} (hx : 0 ≤ x)
    (hx' : x < (2 : ℤ)^(293888*w n*dCount))
    (v : ℕ × ℕ → ℤ) (hv : ∀ i ∈ blocks n, |v i| ≤ (2 : ℤ)^cap n)
    (hc : (∑ i ∈ blocks n, v i) - 2^64*x = 2^(frozenBits n+1)*c) : |c| < (2 : ℤ)^extra := by
  have hrows : (rows n : ℤ) + 1 ≤ 2^182 := by
    have h := cost_le hs
    have hn := hs.2
    unfold cost extra at h
    omega
  have hsum : |∑ i ∈ blocks n, v i| ≤ (rows n : ℤ) * 2^cap n := by
    calc
      _ ≤ ∑ i ∈ blocks n, |v i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ blocks n, (2 : ℤ)^cap n := sum_le_sum (s := blocks n) (fun i hi => hv i hi)
      _ = _ := by rw [sum_const, num_blocks, nsmul_eq_mul]
  have hm : 64 + 293888*w n*dCount ≤ cap n := by
    unfold cap frozenBits
    omega
  have hj : 182 + cap n < frozenBits n + 1 + extra := by
    unfold cap extra period
    omega
  exact carry_scale (N := frozenBits n+1) (k := extra) (L := cap n)
    hrows hj (mag_target hx hx' hm) hsum hc

private theorem sum_diffs {G : Type} [AddCommGroup G] [DecidableEq G]
    {ι : Type} {s : Finset ι} {T : Finset G} (v : ι → G) (h : ∀ i ∈ s, v i ∈ T - T) :
    (∑ i ∈ s, v i) ∈ s.card • T - s.card • T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty, sum_empty, zero_nsmul]
    exact Finset.mem_sub.mpr ⟨0, zero_mem_zero, 0, zero_mem_zero, sub_zero _⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, succ_nsmul, add_comm (s.card • T)]
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp (h i (mem_insert_self _ _))
    obtain ⟨c,hc,d,hd,hf⟩ := Finset.mem_sub.mp (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [← he,← hf,sub_add_sub_comm]
    exact Finset.sub_mem_sub (Finset.add_mem_add ha hc) (Finset.add_mem_add hb hd)

private theorem combine {G : Type} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} {k l : ℕ} {v c y : G}
    (hv : v ∈ k • T - k • T) (hc : c ∈ l • T - l • T) (hcast : v - y = c) :
    y ∈ (k+l) • T - (k+l) • T := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_sub.mp hv
  obtain ⟨d,hd,e,he,hde⟩ := Finset.mem_sub.mp hc
  rw [add_nsmul]
  refine Finset.mem_sub.mpr
    ⟨a+e, Finset.add_mem_add ha he, b+d, Finset.add_mem_add hb hd, ?_⟩
  calc
    a+e-(b+d) = (a-b)-(d-e) := by abel
    _ = _ := by rw [hab,hde,← hcast,sub_sub_cancel]


/-- For each projected class, combine the diagonal pairs and the signed
carry correction. Leaves the leading and correction arithmetic abstract. -/
private theorem member {n : ℕ} {z y : ℤ} (hs : Size n) (hl : Lead n z y)
    (k l : ℕ) (hk : extra = k) (hlk : l = rows n + k)
    (hcorr : ∀ c : ℤ, |c| < (2 : ℤ)^k →
      (2 : ZMod (P n))^(frozenBits n+1) * (c : ZMod (P n)) ∈
        k • shifts n z y - k • shifts n z y)
    {j : ℤ} (h : Window.Hit (w n) (P n) j) :
    (j : ZMod (P n)) ∈ l • shifts n z y - l • shifts n z y := by
  classical
  unfold Window.Hit at h
  rw [← dCount_eq] at h
  obtain ⟨x,hx,hd,r,hr⟩ := h
  obtain ⟨a,b,d,ha,hb,he⟩ := hd
  have he' : 2^64 * (Q * (x : ℤ)) = Window.middle (w n) dCount a b + 2^(frozenBits n+1)*d := by
    unfold frozenBits
    exact he
  have hp := fun i (hi : i ∈ blocks n) => pair (i := i) hs hl ha hb hi
  choose! v hv using hp
  obtain ⟨c,hc⟩ := quotient he' v (fun i hi => (hv i hi).2.2)
  have hx' : (x : ℤ) < (2 : ℤ)^(293888*w n*dCount) := by exact_mod_cast hx
  have hm := magnitude hs (Int.natCast_nonneg _) hx' v (fun i hi => (hv i hi).2.1) hc
  rw [hk] at hm
  have hv' := sum_diffs (s := blocks n) (T := shifts n z y) (fun i => (v i : ZMod (P n)))
    (fun i hi => (hv i hi).1)
  have hcard : l = (blocks n).card + k := by rw [num_blocks, hlk]
  generalize (blocks n).card = r₀ at hv' hcard
  have hcast := congrArg (fun t : ℤ => (t : ZMod (P n))) hc
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast] at hcast
  rw [hr, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, Int.cast_pow, Int.cast_ofNat, hcard]
  exact combine (k := r₀) (l := k) (T := shifts n z y)
    (v := ∑ i ∈ blocks n, (v i : ZMod (P n)))
    (c := (2 : ZMod (P n))^(frozenBits n+1) * (c : ZMod (P n)))
    (y := (2 : ZMod (P n))^64 * x) hv' (hcorr c hm) hcast

private theorem count_from_hits {n : ℕ} (hs : Size n) (S : Finset (ZMod (P n)))
    (hm : ∀ j : ℤ, Window.Hit (w n) (P n) j → (j : ZMod (P n)) ∈ S) :
    (2^53-1)*P n ≤ 2^53*S.card := by
  classical
  have hp : P n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have h := Window.projected (w_min hs) hp (modulus_le hs)
  have hs' : ((Sᶜ.card : ℕ) : ℤ) ≤
      Window.total (P n) (fun i => Window.missed (w n) (P n) (i : ℤ)) := by
    calc
      _ = ∑ x : ZMod (P n), if x ∈ Sᶜ then (1 : ℤ) else 0 := by
        rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ ≤ ∑ x : ZMod (P n), Window.missed (w n) (P n) (x.val : ℤ) := by
        refine sum_le_sum fun x _ => ?_
        unfold Window.missed
        split
        · rename_i hx
          have hnot : ¬Window.Hit (w n) (P n) (x.val : ℤ) := by
            intro he
            have hm' := hm _ he
            rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hm'
            exact (mem_compl.mp hx) hm'
          rw [ite_eq_right hnot]
        · split <;> omega
      _ = _ := by
        rw [as_sum]
        refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr u.val_lt) ?_ ?_ ?_
        · exact fun _ _ _ _ e => ZMod.val_injective (P n) e
        · intro i hi
          exact ⟨(i : ZMod (P n)), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
        · intro u _
          rfl
  rw [card_compl, ZMod.card] at hs'
  omega

/-- Quantitative difference cover from the two arithmetic interfaces. -/
theorem cover_from_rows {n : ℕ} (hs : Size n) (z y : ℤ)
    (hl : ∀ (b : ℕ → ℕ) (B : ℕ), b 1 ≤ B → 0 < b 64 →
      (∀ j : ℕ, 1 ≤ j → j < 64 → b (j+1) < b j) → B + period < 4*n →
      ∃ e : ℕ, B < e ∧ e ≤ B + period ∧ ∃ v : ℤ,
        base n z y - (2^e + tail b) = Q*v ∧ (v : ZMod (P n)) ∈ shifts n z y)
    (hcorr : ∀ c : ℤ, |c| < (2 : ℤ)^extra →
      (2 : ZMod (P n))^(bits n+1) * (c : ZMod (P n)) ∈
        extra • shifts n z y - extra • shifts n z y) :
    (2^53-1)*P n ≤ 2^53*(cost n • shifts n z y - cost n • shifts n z y).card :=
  by
    rw [bits_eq] at hcorr
    generalize hlk : cost n = l
    unfold cost at hlk
    generalize hk : extra = k at hcorr hlk
    exact count_from_hits hs _ (fun _ h => member hs hl k l hk hlk.symm hcorr h)

#print axioms cover_from_rows

end Route360
