import ModalDL.Demand.Prefix

/-! Treat the earliest choice as the most significant bit. Advancing
the last unset bit before a rejected prefix, then clearing the suffix,
skips precisely the remaining assignments with this prefix. -/
namespace ModalDL.Demand
variable {y z : Row} {i j k w : Nat}

def rank (y : Row) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * rank y n + (if y n then 1 else 0)

theorem limited (y : Row) (w : Nat) : rank y w < 2^w := by
  induction w with
  | zero => exact Nat.zero_lt_succ 0
  | succ w ih =>
    rw [rank,Nat.pow_succ]
    split <;> omega

theorem grows (a : i ≤ j) (h : rank y i < rank z i) : rank y j < rank z j := by
  induction a with
  | refl => exact h
  | step _ ih =>
    rw [rank,rank]
    split <;> split <;> omega

theorem at_prefix (a : i ≤ j) (h : rank y j ≤ rank z j) :
    rank y i ≤ rank z i :=
  Nat.le_of_not_gt (fun u => Nat.not_lt_of_ge h (grows a u))

theorem agree_rank : agree y z i ↔ rank y i=rank z i := by
  induction i with
  | zero => exact iff_of_true (by intro r h; omega) rfl
  | succ i ih =>
    rw [rank,rank]
    constructor
    · intro h
      rw [ih.mp (h.take (Nat.le_succ i)),h i (Nat.lt_succ_self i)]
    · intro e r g
      have a : rank y i = rank z i := by split at e <;> split at e <;> omega
      by_cases b : r<i
      · exact ih.mpr a r b
      · have : r=i := by omega
        subst r
        cases t : y i <;> cases u : z i <;> simp [t,u] at * <;> omega

theorem least (c : clear y i) (g : i ≤ w) (h : rank y i ≤ rank z i) :
    rank y w ≤ rank z w := by
  induction g with
  | refl => exact h
  | step e ih =>
    rw [rank,rank,if_neg (by rw [c _ e]; decide)]
    omega

def previous (y : Row) : Nat → Option Nat
  | 0 => none
  | k+1 => if y k then previous y k else some k

def advance (y : Row) (i : Nat) : Row :=
  fun r => if r < i then y r else decide (r=i)

theorem erased (y : Row) (i : Nat) : clear (advance y i) (i+1) := by
  intro r hr
  simp [advance,show ¬r<i by omega,show r≠i by omega]

theorem no_more (g : previous y k = none) : rank y k+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [previous] at g
    split at g
    · rename_i t
      have := ih g
      rw [rank,if_pos t,Nat.pow_succ]
      omega
    · contradiction

theorem plus_one (h : previous y k=some i) :
    i < k ∧ rank (advance y i) k=rank y k+1 := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [previous] at h
    split at h
    · rename_i b
      obtain ⟨a,t⟩ := ih h
      rw [rank,rank,t,if_pos b,erased y i k a]
      refine ⟨by omega,?_⟩
      simp only [Bool.false_eq_true,if_false]
      omega
    · rename_i b
      have e := Option.some.inj h
      subst i
      have f : agree (advance y k) y k := fun r g => if_pos g
      rw [rank,rank,agree_rank.mp f,if_neg b,if_pos (by simp [advance])]
      exact ⟨Nat.lt_succ_self _,by omega⟩

end ModalDL.Demand
