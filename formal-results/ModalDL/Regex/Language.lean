import ModalDL.Automata

/-! Regular expressions used to compile oriented role grammars. -/
namespace ModalDL.Regex
open DL Roles
variable {A : Type}

abbrev Lang (A : Type) := List A → Prop

def dot (p q : Lang A) : Lang A := fun w => ∃ u v, w = u++v ∧ p u ∧ q v

inductive Many (p : Lang A) : Lang A
  | nil : Many p []
  | add {x y} : p x → Many p y → Many p (x++y)

namespace Many
variable {p : Lang A} {x y : List A}

theorem once (h : p x) : Many p x := by simpa using add h nil

theorem append (a : Many p x) (b : Many p y) : Many p (x++y) := by
  induction a with
  | nil => exact b
  | add h _ ih =>
    rw [List.append_assoc]
    exact add h ih

theorem snoc {q : Lang A} (h : Many p x)
    (g : ∀ u v, q u → p v → q (u++v)) (a : q y) : q (y++x) := by
  induction h generalizing y with
  | nil => simpa
  | add e _ ih =>
    rw [← List.append_assoc]
    exact ih (g _ _ a e)

theorem pre {q : Lang A} (h : Many p x)
    (g : ∀ u v, p u → q v → q (u++v)) (a : q y) : q (x++y) := by
  induction h with
  | nil => exact a
  | add e _ ih =>
    rw [List.append_assoc]
    exact g _ _ e ih

end Many

theorem dot_assoc (p q z : Lang A) : dot (dot p q) z = dot p (dot q z) := by
  funext w
  apply propext
  constructor
  · rintro ⟨_,y,rfl,⟨u,v,rfl,a,b⟩,c⟩
    exact ⟨_,_,List.append_assoc ..,a,v,y,rfl,b,c⟩
  · rintro ⟨x,_,rfl,a,⟨u,v,rfl,b,c⟩⟩
    exact ⟨_,_,(List.append_assoc ..).symm,⟨x,u,rfl,a,b⟩,c⟩

inductive E (A : Type)
  | empty
  | eps
  | lit (a : A)
  | alt (x y : E A)
  | seq (x y : E A)
  | star (x : E A)

namespace E

def accepts : E A → Lang A
  | .empty => fun _ => False
  | .eps => fun w => w = []
  | .lit a => fun w => w = [a]
  | .alt x y => fun w => x.accepts w ∨ y.accepts w
  | .seq x y => dot x.accepts y.accepts
  | .star x => Many x.accepts

def size : E A → Nat
  | .alt a b | .seq a b => 1+a.size+b.size
  | .star a => 1+a.size
  | _ => 1

theorem pos (e : E A) : 0 < e.size := by cases e <;> simp [size] <;> omega

def union : List (E A) → E A
  | [] => .empty
  | x::xs => .alt x (union xs)

def word (z : A → E A) : List A → E A
  | [] => .eps
  | a::w => .seq (z a) (word z w)

theorem union_iff (xs : List (E A)) (w) :
    (union xs).accepts w ↔ ∃ x ∈ xs, x.accepts w := by
  induction xs <;> simp [union,accepts, *]

theorem union_map {B : Type} (f : B → E A) (xs : List B) (w) :
    (union (xs.map f)).accepts w ↔ ∃ x ∈ xs, (f x).accepts w :=
  (union_iff ..).trans (Query.any_map ..)

theorem word_iff (z : A → E A) (xs w : List A) :
    (word z xs).accepts w ↔ Subst (fun a => (z a).accepts) xs w := by
  induction xs generalizing w with
  | nil =>
    exact ⟨by rintro rfl; exact .nil,by intro h; cases h; rfl⟩
  | cons a xs ih =>
    rw [word,accepts]
    constructor
    · rintro ⟨x,y,rfl,h,g⟩
      exact .cons h ((ih _).mp g)
    · intro h
      cases h with
      | cons e g => exact ⟨_,_,rfl,e,(ih _).mpr g⟩

theorem union_size (xs : List (E A)) :
    (union xs).size = 1+xs.length+total size xs := by
  induction xs <;> simp only [union,size,List.length_cons,List.length_nil,total_nil,total_cons, *] <;>
    omega

theorem word_size (z : A → E A) (xs : List A) :
    (word z xs).size = 1+xs.length+total (fun a => (z a).size) xs := by
  induction xs <;> simp only [word,size,List.length_cons,List.length_nil,total_nil,total_cons, *] <;>
    omega

end E
end ModalDL.Regex
