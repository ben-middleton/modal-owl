import ModalDL.Presence.Semantics

/-! Laws at public occurrences and a two-world separation of identity
from existence. No assumption about the datatype map is needed. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

section S5
variable (f : Frame s d.map) (c : Concept s)

/-- Each accessible world is tested on the union of the local domains.
The existential and universal modal clauses use the same set of worlds. -/
theorem diamond_extension (total : f.Shared) (w i) :
    extension d f (.possible c) w i ↔ somewhere f i ∧ ∃ v, extension d f c v i := by
  constructor
  · rintro ⟨dom,x,rfl,v,y,e,h⟩
    exact ⟨dom,v,dom,y,e.symm,h⟩
  · rintro ⟨dom,v,_,y,rfl,h⟩
    obtain ⟨x,e⟩ := total v y w
    exact ⟨dom,x,e.symm,v,y,e.symm,h⟩

theorem box_extension (total : f.Shared) (w i) :
    extension d f (.necessary c) w i ↔ somewhere f i ∧ ∀ v, extension d f c v i := by
  constructor
  · rintro ⟨dom,x,rfl,h⟩
    refine ⟨dom,fun v => ?_⟩
    obtain ⟨y,e⟩ := total w x v
    exact ⟨dom,y,e.symm,h v y e⟩
  · rintro ⟨dom,h⟩
    obtain ⟨_,x,rfl,_⟩ := h w
    refine ⟨dom,x,rfl,fun v y e => ?_⟩
    obtain ⟨_,z,g,hz⟩ := h v
    exact f.inj v z y (g.trans e) ▸ hz

theorem dual (w x) :
    member d f (.necessary c) w x ↔ member d f (.neg (.possible (.neg c))) w x := by
  simp [member,holdsAt]

theorem reflexivity (w x) :
    (member d f (.necessary c) w x → member d f c w x) ∧
    (member d f c w x → member d f (.possible c) w x) :=
  ⟨fun h => ⟨h.1,h.2 w x rfl⟩,fun h => ⟨h.1,w,x,rfl,h.2⟩⟩

theorem stable {p : Concept s}
    (same : ∀ w x u y, f.id w x = f.id u y →
      (holdsAt d f p w x ↔ holdsAt d f p u y)) (w x) :
    (member d f (.possible p) w x ↔ member d f p w x) ∧
    (member d f (.necessary p) w x ↔ member d f p w x) :=
  ⟨⟨fun ⟨hx,u,y,e,h⟩ => ⟨hx,(same w x u y e).mpr h⟩,(reflexivity f p w x).2⟩,
   ⟨(reflexivity f p w x).1,fun h => ⟨h.1,fun u y e => (same w x u y e).mp h.2⟩⟩⟩

theorem collapse (w x) :
    ((member d f c.possible.possible w x ↔ member d f c.possible w x) ∧
     (member d f c.possible.necessary w x ↔ member d f c.possible w x)) ∧
    ((member d f c.necessary.possible w x ↔ member d f c.necessary w x) ∧
     (member d f c.necessary.necessary w x ↔ member d f c.necessary w x)) := by
  constructor <;> apply stable <;> intro w x u y e <;> simp only [holdsAt,e]

/-- A nominal inclusion requires C wherever the object exists. Inside
the box the implication from existence has to be made explicit. -/
theorem necessary_instance (dom : Domains f) (a : Fin s.names) :
    member d f (.necessary (.either (.neg .top) c)) f.point ((f.loc f.point).rigid a) ↔
      ∀ w x, member d f (.oneOf [.inl a]) w x → member d f c w x := by
  simp only [member,holdsAt,List.mem_singleton,exists_eq_left,and_self_left]
  constructor
  · rintro ⟨_,h⟩ w x ⟨hx,rfl⟩
    exact ⟨hx,(h w _ (f.rigid ..)).resolve_left (fun no => no hx)⟩
  · refine fun h => ⟨dom.2 (.inl a),fun u y e => ?_⟩
    by_cases hy : live f u y
    · exact Or.inr (h u y ⟨hy,f.inj u _ _ (e.symm.trans (f.rigid f.point u a))⟩).2
    · exact Or.inl hy

theorem possible_absence (w x) :
    member d f (.possible (.neg .top)) w x ↔
      live f w x ∧ ∃ u y, f.id w x = f.id u y ∧ ¬live f u y := Iff.rfl

theorem no_local_absence (o : Document s) (d : Directory) :
    ¬answer o d (.satisfiability (.neg .top)) :=
  fun ⟨_,_,_,hx,h⟩ => h hx

/-- Identity can be tested by a single inclusion. The actual domain
prevents the antecedent from being empty throughout the cluster. -/
theorem nominal_inclusion (o : Document s) (d : Directory) (a b : Fin s.names) :
    answer o d (.subclass (.oneOf [.inl a]) (.oneOf [.inl b])) ↔
      ∀ f, Models o d f → ∀ w, (f.loc w).rigid a = (f.loc w).rigid b := by
  simp only [answer,member,holdsAt,List.mem_singleton,exists_eq_left,and_self_left]
  constructor
  · intro h g ok w
    have e := (h g ok g.point _ ⟨ok.2.1.2 (.inl a),rfl⟩).2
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

theorem example_model (d : Directory) : Models empty d (disjoint d) :=
  ⟨fun _ x _ => ⟨x,rfl⟩,⟨fun w => ⟨w,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,by simp [empty]⟩

theorem possible_nonexistence (d : Directory) :
    answer empty d (.satisfiability (.possible (.neg .top))) ∧
    ¬answer empty d (.instanceOf a (.necessary .top)) := by
  have absent : ¬live (disjoint d) true false := fun h => Bool.false_ne_true h.2
  exact ⟨⟨_,example_model d,false,⟨rfl,rfl⟩,true,false,rfl,absent⟩,
    fun h => absent ((h _ (example_model d)).2 true false rfl)⟩

/-- Agreement on all present subjects does not allow substitution under
possibility. The absent slice of the outer complement distinguishes them. -/
theorem local_equivalence_not_modal (d : Directory) :
    answer empty d (.subclass (.neg .top) .bot) ∧
    answer empty d (.subclass .bot (.neg .top)) ∧
    ¬answer empty d (.subclass (.possible (.neg .top)) (.possible .bot)) := by
  refine ⟨fun _ _ _ _ h => False.elim (h.2 h.1),fun _ _ _ _ h => False.elim h.2,?_⟩
  intro sub
  obtain ⟨f,ok,x,hx⟩ := (possible_nonexistence d).1
  obtain ⟨_,_,_,_,bad⟩ := sub f ok f.point x hx
  exact bad

theorem actual_only (d : Directory) :
    answer empty d (.instanceOf a existsA) ∧ ¬answer empty d (.subclass .top existsA) := by
  constructor
  · intro f h
    exact (universal_nominal f _ _ _).mpr ⟨h.2.1.2 (.inl a),h.2.1.2 (.inl a)⟩
  · intro h
    have here := h (disjoint d) (example_model d) true true ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    have bad := ((universal_nominal (disjoint d) true true (.inl a)).mp here).2
    exact Bool.false_ne_true bad.2

end Example
end ModalDL.Presence
