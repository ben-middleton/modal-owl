import ModalDL.Balance.Columns

namespace ModalDL.Balance
open Classical DL
noncomputable section
variable {A : Type} {xs : List A}

theorem idx {i} (d : xs.Nodup) (h : i < xs.length) : xs.idxOf xs[i]=i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨k,l⟩ := List.nodup_cons.mp d
    cases i with
    | zero => simp
    | succ i =>
      have e : i < xs.length := Nat.lt_of_succ_lt_succ h
      have ne : a ≠ xs[i] := fun z => k (z.symm ▸ List.getElem_mem e)
      simp [List.idxOf_cons,cond_eq_if,ne,ih l e]

def indicator (xs : List A) (v : Nat) (a : A) := (v.testBit (xs.idxOf a)).toNat

theorem ind_le (v) (x) : indicator xs v x ≤ 1 := by
  unfold indicator; cases Nat.testBit .. <;> decide

theorem unique {i j : Fin (2^xs.length)} (d : xs.Nodup)
    (h : ∀ x ∈ xs, indicator xs i x = indicator xs j x) : i=j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases u : k < xs.length
  · have e := h _ (List.getElem_mem u)
    rw [indicator,indicator,idx d u] at e
    cases a : i.val.testBit k <;> cases b : j.val.testBit k <;> simp_all
  · have l : 2^xs.length ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt l),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt l)]

/-- A nonnegative integer combination of zero-one columns has a
representation on at most `8 d²` columns, with the same row sums. -/
theorem sparse (rows : List (A → Prop)) (d : xs.Nodup) (w : A → Nat) :
    ∃ ys z, ys.Sublist xs ∧ ys.length ≤ 8*rows.length*rows.length ∧
      (∀ x ∈ ys, 0 < z x) ∧ ∀ p ∈ rows, sum ys z p=sum xs w p := by
  let ok (ys : List A) := ys.Sublist xs ∧ ∃ z : A → Nat,
    (∀ x ∈ ys, 0 < z x) ∧ ∀ p ∈ rows, sum ys z p=sum xs w p
  have ex : ∃ ys, ok ys :=
    ⟨choose (fun x => 0<w x) xs,List.filter_sublist,w,
      fun x k => ((mem_choose _).mp k).2,fun p _ => sum_keep p⟩
  obtain ⟨ys,⟨sub,z,pos,e⟩,min⟩ := minimum ok List.length ex
  have nd := d.sublist sub
  have mono {i j : Nat}
      (eq : ∀ p ∈ rows, sum ys (indicator ys i) p=sum ys (indicator ys j) p)
      (a) (ha : a ∈ ys) : indicator ys i a ≤ indicator ys j a := by
    apply Nat.le_of_not_lt
    intro b
    obtain ⟨us,r,sub',l,h,k⟩ :=
      step_down (w:=z) rows (fun x _ => ind_le i x) eq ⟨a,ha,b⟩
    exact Nat.not_le_of_lt l (min us ⟨sub'.trans sub,r,h,fun p v => (k p v).trans (e p v)⟩)
  refine ⟨ys,z,sub,narrow ?_,pos,e⟩
  refine box rows (fun i p => sum ys (indicator ys i) p) (fun i p _ => ?_) ?_
  · simpa using Nat.lt_succ_of_le (sum_bound (p:=p) (xs:=ys) (fun x _ => ind_le i x))
  · exact fun i j h => unique nd (fun x k => Nat.le_antisymm (mono h x k)
      (mono (fun p l => (h p l).symm) x k))

end
end ModalDL.Balance
