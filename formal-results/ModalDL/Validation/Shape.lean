import ModalDL.Validation.Rank

namespace ModalDL.Validation
open DL Roles Regex
variable {A : Type} [DecidableEq A]

def smaller (p : A → Nat) (a : A) (w : List A) :=
  w.all fun b => decide (p b < p a)

def first (t : Table A) (p : A → Nat) (a : A) : List A → Bool
  | [] => false
  | b::xs => both t b a && smaller p a xs

def pair (t : Table A) (a : A) : List A → Bool
  | [b,c] => both t b a && both t c a
  | _ => false

def shape (t : Table A) (p : A → Nat) (a : A) (w : List A) :=
  smaller p a w || first t p a w || first t p a w.reverse || pair t a w

variable (g : Grammar A) (p : A → Nat)

omit [DecidableEq A] in
theorem smaller_iff (a w) : smaller p a w=true ↔ Lower p a w := by
  simp [smaller,Lower]

theorem first_iff (a w) : first (paths g) p a w=true ↔
    ∃ b xs, w=b::xs ∧ Same g.rule b a ∧ Lower p a xs := by
  cases w <;> simp only [first,Bool.and_eq_true,smaller_iff,mutual_path] <;> simp [and_assoc]

theorem last_iff (a w) : first (paths g) p a (List.reverse w)=true ↔
    ∃ b xs, w=xs++[b] ∧ Same g.rule b a ∧ Lower p a xs := by
  rw [first_iff]
  constructor
  · rintro ⟨b,xs,h,u,v⟩
    refine ⟨b,xs.reverse,?_,u,fun i hi => v i (List.mem_reverse.mp hi)⟩
    exact (List.reverse_reverse w).symm.trans (by rw [h,List.reverse_cons])
  · rintro ⟨b,xs,rfl,u,v⟩
    exact ⟨b,xs.reverse,by simp,u,fun i hi => v i (List.mem_reverse.mp hi)⟩

theorem pair_iff (a w) : pair (paths g) a w=true ↔
    ∃ b c, w=[b,c] ∧ Same g.rule b a ∧ Same g.rule c a := by
  rcases w with _|⟨b,_|⟨c,_|z⟩⟩ <;>
    simp only [pair,Bool.and_eq_true,mutual_path] <;> simp [and_assoc]

theorem shape_iff (a w) :
    shape (paths g) p a w=true ↔ Shape g.rule p a w := by
  rw [shape,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,last_iff,first_iff,
    smaller_iff,pair_iff]
  constructor
  · rintro (((u|⟨b,xs,rfl,h,u⟩)|⟨b,xs,rfl,h,u⟩)|⟨b,c,rfl,h,u⟩)
    · exact .strict u
    · exact .left h u
    · exact .right h u
    · exact .trans h u
  · intro h
    cases h with
    | strict h => exact .inl (.inl (.inl h))
    | left h u => exact .inl (.inl (.inr ⟨_,_,rfl,h,u⟩))
    | right h u => exact .inl (.inr ⟨_,_,rfl,h,u⟩)
    | trans h u => exact .inr ⟨_,_,rfl,h,u⟩

def checkOrder (t : Table A) :=
  let units := paths g
  let p := rankOf g.alphabet t
  g.rules.all fun z => shape units p z.1 z.2

theorem order_iff (inv : A → A) (h : ∀ a, inv (inv a)=a) :
    checkOrder g (paths (dependencies g inv)) = true ↔ Regular inv g.rule := by
  rw [checkOrder,List.all_eq_true,regular g inv h]
  constructor
  · exact fun z a w k => (shape_iff g _ a w).mp (z (a,w) k)
  · exact fun z y k => (shape_iff g _ _ _).mpr (z _ _ k)

end ModalDL.Validation
