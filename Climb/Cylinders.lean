import Std

/-!
A row enumerates a finite arithmetic progression with a power-of-two length.
Splitting its indices by parity gives two rows with twice the stride.
-/
namespace Cylinders

def row (base stride bits : Nat) : List Nat :=
  (List.range (2^bits)).map (fun i => base + stride*i)

@[simp] theorem row_length (base stride bits : Nat) :
    (row base stride bits).length = 2^bits := by
  simp [row]

theorem mem_row {n base stride bits : Nat} :
    n ∈ row base stride bits ↔ ∃ i < 2^bits, n = base + stride*i := by
  simp only [row, List.mem_map, List.mem_range, eq_comm]

theorem row_nodup (base stride bits : Nat) (pos : 0 < stride) :
    (row base stride bits).Nodup := by
  unfold row List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun hne heq =>
    hne (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel heq))) List.nodup_range

-- Move the last even entry past the preceding odd entries.
private theorem split_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map (fun i => f (i*2)) ++
      (List.range n).map (fun i => f (i*2+1))).Perm ((List.range (n*2)).map f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*2 = n*2+1+1 by omega]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    refine (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans ?_
    rw [← List.append_assoc]
    exact ih.append_right _

theorem split_row (base stride bits : Nat) :
    (row base (2*stride) bits ++ row (base+stride) (2*stride) bits).Perm
      (row base stride (bits+1)) := by
  simpa only [row, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 2,
    Nat.mul_left_comm stride 2, Nat.mul_assoc, ← Nat.add_assoc, Nat.add_right_comm base _ stride]
    using split_range (fun i => base + stride*i) (2^bits)

#print axioms row_nodup
#print axioms split_row
end Cylinders
