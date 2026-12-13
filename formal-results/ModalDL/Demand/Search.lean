import ModalDL.Demand.Jump

namespace ModalDL.Demand
variable {n m : Nat} {p : Problem n m} {check : Check n m}

def visit (check : Check n m) : Nat → Row → Nat → Bool
  | 0, _, _ => false
  | fuel+1, y, fixed =>
    let w := width n m
    if passes check y w then true else
    let stop := firstBad (passes check y) w fixed w
    match previous y stop with
    | none => false
    | some i => visit check fuel (advance y i) (i+1)

theorem visit_correct (ok : Correct p check) {fuel y fixed}
    (a : fixed ≤ width n m) (b : clear y fixed)
    (h : 2^(width n m) ≤ rank y (width n m)+fuel) :
    visit check fuel y fixed=true ↔
      ∃ z, rank y (width n m) ≤ rank z (width n m) ∧ wins p z := by
  let w := width n m
  induction fuel generalizing y fixed with
  | zero => have := limited y (width n m); omega
  | succ fuel ih =>
    simp only [visit]
    split
    · rename_i g
      exact iff_of_true rfl ⟨y,Nat.le_refl _,(pass_full ok y).mp g⟩
    · rename_i g
      let j := firstBad (passes check y) w fixed w
      obtain ⟨lo,hi,fail,_⟩ := firstBad_spec (fuel:=w) (passes_mono ok) a g (Nat.sub_le ..)
      have move {z} (e : rank y w ≤ rank z w) (s : wins p z) : rank y j < rank z j := by
        have c : clear y j := fun i u => b i (Nat.le_trans lo u)
        have d : rank y j ≠ rank z j := fun r =>
          fail (pass_prefix ok s (agree_rank.mpr r) hi c)
        exact Nat.lt_of_le_of_ne (at_prefix hi e) d
      split
      · rename_i done
        have t : rank y j+1 = 2^j := no_more done
        refine iff_of_false Bool.false_ne_true ?_
        rintro ⟨z,e,s⟩
        have := move e s
        have := limited z j
        omega
      · rename_i i step
        obtain ⟨l,t⟩ := plus_one (k:=j) step
        have g' := grows (j:=width n m) hi (show rank y j < rank (advance y i) j by omega)
        refine (ih (Nat.le_trans l hi) (erased y i) (by omega)).trans ?_
        constructor
        · exact fun ⟨z,e,s⟩ => ⟨z,Nat.le_trans (Nat.le_of_lt g') e,s⟩
        · rintro ⟨z,e,s⟩
          have c : clear (advance y i) j := fun r u => erased y i r (Nat.le_trans l u)
          exact ⟨z,least c hi (by rw [t]; exact move e s),s⟩

def search (check : Check n m) :=
  let v := relaxed n m
  localTest check v && solve check v &&
    visit check (2^(width n m)) (fun _ => false) 0

theorem correct (ok : Correct p check) :
    search check=true ↔ Nonempty (Cluster p) := by
  have r : rank (fun _ => false) (width n m) = 0 := by
    generalize width n m = w
    induction w <;> simp [rank, *]
  rw [search,Bool.and_eq_true,Bool.and_eq_true,visit_correct ok
    (Nat.zero_le _) (fun _ _ => rfl) (by omega),r]
  constructor
  · rintro ⟨_,y,_,g⟩
    exact whole_correct.mp ⟨y,g⟩
  · rintro ⟨c⟩
    obtain ⟨X,k⟩ := relax c
    obtain ⟨y,g⟩ := whole_correct.mpr (Nonempty.intro c)
    exact ⟨⟨feasible_of_solution ok k,(solve_correct ok).mpr ⟨X,k⟩⟩,y,Nat.zero_le _,g⟩

end ModalDL.Demand
