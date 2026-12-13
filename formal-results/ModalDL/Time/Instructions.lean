import ModalDL.Time.Wire

/-! A fixed instruction set. Numeric operations use binary arithmetic.
The only operation allocating a list from a number is capped by the
size of an explicit second argument. The search and duplicate removal
instructions compare unabridged finite trees structurally. -/
namespace ModalDL.Time
open DL

inductive Op
  | left | right | shape | serialize
  | add | mul | log | mass | length | le | sum
  | range | append | concat | unique | index | get | chain
deriving DecidableEq

namespace D

/-- Right-associate a list under a binary operation with a fixed tag. -/
def chain (tag tail : D) : List D → D
  | [] => tail
  | a::xs => node tag a (chain tag tail xs)

theorem chain_size (tag tail : D) (l : List D) :
    (chain tag tail l).mass = tail.mass + l.length*(2+tag.mass) + total mass l := by
  induction l <;> simp only [chain,node,mass,List.length_cons,List.length_nil,Nat.succ_mul,
    Nat.zero_mul,total_nil,total_cons, *] <;> omega

def indices (k : Nat) : D := seq num (List.range k)
def join (xs : List D) := seq id (xs.flatMap D.list)

theorem indices_bound (k : Nat) : (indices k).mass ≤ 1+k+k*(1+k) := by
  refine seq_bound num (xs:=List.range k) (by simp) ?_
  intro a ha
  have := List.mem_range.mp ha
  rw [mass]
  have := Nat.log2_le_self a
  omega

theorem join_bound (xs : List D) : (join xs).mass ≤ (seq id xs).mass := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have a := seq_append id x.list (xs.flatMap list)
    have := normalize x
    unfold join at *
    rw [List.flatMap_cons,seq,mass]
    simp only [id_eq] at *
    omega

theorem distinct_bound (xs : List D) : (seq id (distinct xs)).mass ≤ (seq id xs).mass := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [distinct,seq,mass]
    split
    · omega
    · rw [seq,mass]; omega

theorem idx_le (xs : List D) (a : D) : xs.idxOf a ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.idxOf_cons,List.length_cons,cond_eq_if]
    split <;> omega

end D

theorem D.sum_bound (x : D) : (total D.nat x.list).log2 ≤ x.mass := by
  induction x with
  | num => simp [list]
  | pair a b _ ih =>
    rw [list,total_cons,mass]
    exact Nat.le_trans (log_sum ..) (by have := a.nat_le; omega)

def Op.run (o : Op) (x : D) : D :=
  match o with
  | .sum => .num (total D.nat x.list)
  | .serialize => D.seq switch x.word
  | .left => x.left
  | .right => x.right
  | .shape => match x with | .num _ => .num 0 | .pair .. => .num 1
  | .le => if x.left.nat ≤ x.right.nat then .num 1 else .num 0
  | .add => .num (x.left.nat+x.right.nat)
  | .mul => .num (x.left.nat*x.right.nat)
  | .log => .num x.nat.log2
  | .mass => .num x.mass
  | .length => .num x.list.length
  | .range => .indices (min x.left.nat x.right.mass)
  | .chain => .chain x.left x.right.left x.right.right.list
  | .append => .seq id (x.left.list++x.right.list)
  | .concat => .join x.list
  | .unique => .seq id (distinct x.list)
  | .index => .num (x.right.list.idxOf x.left)
  | .get => x.right.list[x.left.nat]?.getD (.num 0)

def cap (n : Nat) := 4+8*n+n*(2+n)
theorem cap_poly : Polynomial cap :=
  .add (.add (.const _) (.mul (.const _) .var)) (.mul .var (.add (.const _) .var))

theorem Op.bound (o : Op) (x : D) : (o.run x).mass ≤ cap x.mass := by
  have a := x.left_le
  have b := x.right_le
  have c := x.left.nat_le
  have h := x.right.nat_le
  have t := x.length_le
  have t' := x.right.length_le
  have u := x.normalize
  have u' := x.left.normalize
  have u'' := x.right.normalize
  cases o with
  | sum =>
    rw [run,D.mass]; unfold cap; have := x.sum_bound; omega
  | serialize =>
    rw [run,D.bits_mass]
    have := x.word_size
    unfold cap; omega
  | range =>
    have := Nat.min_le_right x.left.nat x.right.mass
    refine Nat.le_trans (D.indices_bound _) ?_
    apply Nat.le_trans _ (cap_poly.mono (Nat.le_trans this b))
    unfold cap; rw [Nat.mul_add,Nat.mul_add]; omega
  | shape => cases x <;> simp only [run,D.mass,cap,Nat.log2_zero] <;>
      have := Nat.log2_le_self 1 <;> omega
  | le =>
    rw [run]; split <;> simp only [D.mass,cap,Nat.log2_zero] <;> have := Nat.log2_le_self 1 <;> omega
  | add =>
    have := D.log_sum x.left.nat x.right.nat
    rw [run,D.mass]; unfold cap; omega
  | mul =>
    have := D.log_product x.left.nat x.right.nat
    rw [run,D.mass]; unfold cap; omega
  | log | mass | length | index =>
    rw [run,D.mass]
    have := Nat.log2_le_self x.mass
    have := Nat.log2_le_self x.list.length
    have := Nat.log2_le_self x.nat.log2
    have := x.nat_le
    have := Nat.log2_le_self (x.right.list.idxOf x.left)
    have := D.idx_le x.right.list x.left
    unfold cap; omega
  | chain =>
    have k := x.right.right.normalize
    rw [D.seq_mass] at k
    have l := x.right.right_le
    have := x.right.left_le
    have u := Nat.mul_le_mul (show x.right.right.list.length ≤ x.mass by omega)
      (Nat.add_le_add_left a 2)
    rw [run,D.chain_size]
    change 1 + x.right.right.list.length + total D.mass x.right.right.list ≤ _ at k
    unfold cap; omega
  | append =>
    have := D.seq_append id x.left.list x.right.list
    rw [run]; unfold cap; omega
  | get =>
    rw [run]
    cases eq : x.right.list[x.left.nat]? with
    | none => simp [cap]; omega
    | some v =>
      have := D.item_le (List.mem_of_getElem? eq)
      simp only [Option.getD_some,cap]
      omega
  | unique =>
    have := D.distinct_bound x.list
    rw [run]; unfold cap; omega
  | concat =>
    have := D.join_bound x.list
    rw [run]; unfold cap; omega
  | _ => rw [run]; unfold cap; omega

end ModalDL.Time
