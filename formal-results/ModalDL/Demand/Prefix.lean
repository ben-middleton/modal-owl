import ModalDL.Demand.Plan

/-! A failed prefix check excludes a whole interval of rigid assignments.
The feasibility test is cheaper. If the full assignment passes it, the
binary search uses the stronger support test throughout. -/
namespace ModalDL.Demand
variable {n m : Nat} {p : Problem n m} {check : Check n m} {y z : Row} {f i j : Nat}

def agree (y z : Row) (k : Nat) := ∀ i, i < k → y i = z i
def clear (y : Row) (k : Nat) := ∀ i, k ≤ i → y i=false

theorem agree.symm (g : agree y z i) : agree z y i := fun _ h => (g _ h).symm
theorem agree.take (g : agree y z j) (e : i ≤ j) : agree y z i :=
  fun _ h => g _ (Nat.lt_of_lt_of_le h e)

theorem weaken {X : Family m} (s : Solution p (plan n m z j) X)
    (a : agree y z i) (e : i ≤ j)
    (b : ∀ r, r < width n m → y r = true → z r = true) :
    Solution p (plan n m y i) X := by
  have one (q) (h : valid p (plan n m z j) X q) : valid p (plan n m y i) X q := by
    obtain ⟨w,g,k,c⟩ := h
    obtain ⟨u,r⟩ := fact_iff.mp g
    refine ⟨w,fact_iff.mpr ⟨?_,r⟩,(goal_eq ..).mpr ((goal_eq ..).mp k),c⟩
    intro t ht l
    rw [a _ l]
    exact u t ht (Nat.lt_of_lt_of_le l e)
  refine ⟨?_,fun t ht r hr => one _ (s.2 t ht r hr)⟩
  intro q h
  apply one
  apply s.1
  cases q with
  | point => exact point_mem _
  | goal => exact goal_mem _
  | named u r =>
    exact (root_pos ..).mpr (b _ (position (label_mem u r)) ((root_pos ..).mp h))
  | other t i => exact (other_mem _ _ _ h).elim

def wins (p : Problem n m) (y : Row) := ∃ X, Solution p (whole n m y) X

def passes (check : Check n m) (y : Row) (i : Nat) :=
  if localTest check (whole n m y) then solve check (plan n m y i)
  else localTest check (plan n m y i)

theorem pass_full (ok : Correct p check) (y : Row) :
    passes check y (width n m)=true ↔ wins p y := by
  unfold passes
  split
  · exact solve_correct ok
  · rename_i g
    exact iff_of_false g (fun ⟨_,h⟩ => g (feasible_of_solution ok h))

theorem pass_prefix (ok : Correct p check) (s : wins p z) (a : agree y z i)
    (e : i ≤ width n m) (g : clear y i) : passes check y i=true := by
  obtain ⟨X,h⟩ := s
  have k := weaken h a e (by
    intro r _ t
    by_cases j : r < i
    · exact (a _ j).symm.trans t
    · exact Bool.noConfusion ((g r (Nat.le_of_not_gt j)).symm.trans t))
  unfold passes
  split
  · exact (solve_correct ok).mpr ⟨X,k⟩
  · exact feasible_of_solution ok k

theorem passes_mono (ok : Correct p check) (g : i ≤ j) (t : passes check y j=true) :
    passes check y i=true := by
  unfold passes at t ⊢
  split at t <;> rename_i h
  · rw [if_pos h]
    obtain ⟨X,hx⟩ := (solve_correct ok).mp t
    exact (solve_correct ok).mpr ⟨X,weaken hx (fun _ _ => rfl) g (fun _ _ => id)⟩
  · rw [if_neg h]
    rw [localTest,List.all_eq_true] at t ⊢
    intro q hq
    obtain ⟨s,b,w,e,l⟩ := (ok ..).mp (t q hq)
    obtain ⟨u,r⟩ := fact_iff.mp b
    exact (ok ..).mpr ⟨s,fact_iff.mpr ⟨fun c hc a => u c hc (Nat.lt_of_lt_of_le a g),r⟩,
      (goal_eq ..).mpr ((goal_eq ..).mp w),e,l⟩

/-- Search the closed interval from low to high, knowing high fails. -/
def firstBad (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | k+1, lo, hi =>
    if lo < hi then
      let mid := lo + (hi-lo-1)/2
      if test mid then firstBad test k (mid+1) hi
      else firstBad test k lo mid
    else hi

theorem firstBad_spec {lo hi fuel} {test : Nat → Bool}
    (mono : ∀ {i j}, i ≤ j → test j=true → test i=true)
    (a : lo ≤ hi) (b : test hi ≠ true) (h : hi-lo ≤ fuel) :
    let j := firstBad test fuel lo hi
    lo ≤ j ∧ j ≤ hi ∧ test j ≠ true ∧ (∀ i, lo ≤ i → i < j → test i=true) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [firstBad]
    exact ⟨a,Nat.le_refl _,b,by intros; omega⟩
  | succ k ih =>
    simp only [firstBad]
    split
    · split
      · rename_i t
        obtain ⟨x,y,z,r⟩ := ih (lo:=lo+(hi-lo-1)/2+1) (by omega) b (by omega)
        refine ⟨by omega,y,z,fun i _ e => ?_⟩
        by_cases g : i ≤ lo+(hi-lo-1)/2
        · exact mono g t
        · exact r i (by omega) e
      · rename_i t
        obtain ⟨x,y,z,r⟩ := ih (lo:=lo) (by omega) t (by omega)
        exact ⟨x,by omega,z,r⟩
    · exact ⟨a,Nat.le_refl _,b,by intros; omega⟩

end ModalDL.Demand
