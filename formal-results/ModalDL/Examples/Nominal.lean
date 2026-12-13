import ModalDL.Direct.Rigid

/-! A nominal inside a diamond invalidates the direct construction. -/
namespace ModalDL.Examples.Nominal
open DL Direct

def s : Sig := ⟨2,0,0,0⟩
def a : Fin s.names := ⟨0,by decide⟩
def b : Fin s.names := ⟨1,by decide⟩

def bad : Input s where
  here := [.conj (.nom (.inl b)) (.conj (.neg (.nom (.inl a))) (Term.dia (.nom (.inl a))))]

variable (d : DataMap)

theorem impossible : ¬Holds bad d := by
  rintro ⟨f,⟨_,h⟩,_⟩
  obtain ⟨x,_,hne,poss⟩ := h _ (List.mem_singleton_self _)
  exact hne ((S5.nominal f a f.point x).1.mp poss)

def singleClass : Model s d where
  loc := {
    Obj := Fin s.names, inhabited := ⟨a⟩, name := Sum.elim id (fun _ => a),
    atom := fun _ _ => False, edges := fun _ _ _ => True,
    row := fun _ _ _ => False, bottom := fun _ _ => id }
  bits _ _ := false

theorem spurious : Ordinary (reduce bad) d := by
  refine ⟨singleClass d,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact (eqv_iff _).mpr ⟨fun _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
  · simp [reduce,bad]
  · simp [reduce,bad]
  · simp [reduce]
  · intro c h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨b,rfl,show b ≠ a by decide,a,trivial,rfl⟩
  · simp [Required,reduce,bad]

theorem excluded : ¬ Fragment bad := by
  intro f
  have h := f.here _ (List.mem_singleton_self _)
  exact Bool.noConfusion h.2.2

end ModalDL.Examples.Nominal
