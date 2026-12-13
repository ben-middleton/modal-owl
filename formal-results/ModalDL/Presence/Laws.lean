import ModalDL.Presence.Semantics

/-! Laws at public occurrences and a two-world separation of identity
from existence. No assumption about the datatype map is needed. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

section S5
variable (f : Frame s d.map) (c : Concept s)

theorem dual (w x) :
    member d f (.necessary c) w x ↔ member d f (.neg (.possible (.neg c))) w x := by
  simp only [member]
  constructor
  · exact fun ⟨hx,h⟩ => ⟨hx,fun ⟨_,u,y,e,hy,n⟩ => n (h u y e hy)⟩
  · exact fun ⟨hx,h⟩ => ⟨hx,fun u y e hy => Classical.byContradiction
      fun n => h ⟨hx,u,y,e,hy,n⟩⟩

theorem reflexivity (w x) :
    (member d f (.necessary c) w x → member d f c w x) ∧
    (member d f c w x → member d f (.possible c) w x) :=
  ⟨fun h => h.2 w x rfl h.1,fun h => ⟨present f c _ _ h,w,x,rfl,h⟩⟩

theorem stable {p : Concept s}
    (same : ∀ w x u y, live f w x → live f u y → f.id w x = f.id u y →
      (member d f p w x ↔ member d f p u y)) (w x) :
    (member d f (.possible p) w x ↔ member d f p w x) ∧
    (member d f (.necessary p) w x ↔ member d f p w x) :=
  ⟨⟨fun ⟨hx,u,y,e,h⟩ => (same w x u y hx (present f p u y h) e).mpr h,
     (reflexivity f p w x).2⟩,
   ⟨(reflexivity f p w x).1,fun h => ⟨present f p w x h,
     fun u y e hy => (same w x u y (present f p w x h) hy e).mp h⟩⟩⟩

theorem collapse (w x) :
    ((member d f c.possible.possible w x ↔ member d f c.possible w x) ∧
     (member d f c.possible.necessary w x ↔ member d f c.possible w x)) ∧
    ((member d f c.necessary.possible w x ↔ member d f c.necessary w x) ∧
     (member d f c.necessary.necessary w x ↔ member d f c.necessary w x)) := by
  constructor <;> apply stable <;> intro w x u y hx hy e <;> simp only [member,hx,hy,e]

theorem necessary_instance (dom : Domains f) (a : Fin s.names) :
    member d f (.necessary c) f.point ((f.loc f.point).rigid a) ↔
      ∀ w x, member d f (.oneOf [.inl a]) w x → member d f c w x := by
  simp only [member,List.mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨_,h⟩ w x ⟨hx,rfl⟩
    exact h w _ (f.rigid ..) hx
  · exact fun h => ⟨dom.2 (.inl a),fun u y e hy =>
      h u y ⟨hy,f.inj u _ _ (e.symm.trans (f.rigid f.point u a))⟩⟩

/-- Identity can be tested by a single inclusion. The actual domain
prevents the antecedent from being empty throughout the cluster. -/
theorem nominal_inclusion (o : Document s) (d : Directory) (a b : Fin s.names) :
    answer o d (.subclass (.oneOf [.inl a]) (.oneOf [.inl b])) ↔
      ∀ f, Models o d f → ∀ w, (f.loc w).rigid a = (f.loc w).rigid b := by
  simp only [answer,member,List.mem_singleton,exists_eq_left]
  constructor
  · intro h g ok w
    have e := (h g ok g.point _ ⟨ok.1.2 (.inl a),rfl⟩).2
    exact g.inj w _ _ ((g.rigid w g.point a).trans
      ((congrArg (g.id g.point) e).trans (g.rigid g.point w b)))
  · exact fun h g ok w _ hx => ⟨hx.1,hx.2.trans (h g ok w)⟩

theorem negative_object (a b : Person s) (r : Role s) :
    fact d f (.edge false a r b) ↔
      ¬(f.loc f.point).rel r ((f.loc f.point).name a) ((f.loc f.point).name b) := by
  simp [fact]

theorem negative_data (a : Person s) (p : P s) (i : Nat) :
    fact d f (.datum false a p i) ↔ ¬(f.loc f.point).row ((f.loc f.point).name a) p (d.literal i) := by
  simp [fact]

end S5

namespace Example
def sig : Sig := ⟨1,0,0,0⟩
def a : Fin sig.names := ⟨0,by decide⟩
def empty : Document sig := ⟨[],[]⟩
def existsA : Concept sig := .some .top (.oneOf [.inl a])

def disjoint (d : Directory) : Frame sig d.map where
  World := Bool
  point := false
  loc w := {
    Obj := Bool, inhabited := ⟨false⟩, name := fun _ => false,
    atom := fun i x => i = 0 ∧ x = w, edges := fun _ _ _ => False,
    row := fun _ _ _ => False, bottom := fun _ _ => id }
  ID := Bool
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl

theorem actual_only (d : Directory) :
    answer empty d (.instanceOf a existsA) ∧ ¬answer empty d (.subclass .top existsA) := by
  constructor
  · intro f h
    exact (universal_nominal f _ _ _).mpr ⟨h.1.2 (.inl a),h.1.2 (.inl a)⟩
  · intro h
    have model : Models empty d (disjoint d) :=
      ⟨⟨fun w => ⟨w,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,by simp [empty]⟩
    have here := h (disjoint d) model true true ⟨rfl,rfl⟩
    have bad := ((universal_nominal (disjoint d) true true (.inl a)).mp here).2
    exact Bool.false_ne_true bad.2

end Example
end ModalDL.Presence
