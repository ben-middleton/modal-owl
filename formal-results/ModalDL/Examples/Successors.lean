import ModalDL.OWL.Questions

/-! The example with two unnamed successors. We retain distinct objects
even when all three modal bits agree. -/
namespace ModalDL.Examples.Successors
open DL OWL

def s : Sig := ⟨1,0,1,0⟩
def a : Fin s.names := ⟨0,by decide⟩
def r : Role s := .fwd ⟨0,by decide⟩
def A : Concept s := .atom 0
def E : Concept s := .atom 1
def C : Concept s := .atom 2
def Z : Concept s := .atom 3
def other : Concept s := .neg (.oneOf [.inl a])
def two : Concept s → Concept s := .card .minimum 2 r
def exampleDoc : Document s :=
  ⟨[.disjoint [A,E],.sub A (.possible E),.sub E (.possible A),.sub C (.possible Z),.sub Z .bot],
   [.member (.inl a) (two (.both A other))]⟩

variable {d : Directory}

/-- The only possible vectors in the order A, E, Z are 000 and 110. -/
theorem vectors {f : Frame s d.map} (h : exampleDoc.models d f)
    (w : f.World) (x : (f.loc w).Obj) :
    (truth d f (.possible A) w x ↔ truth d f (.possible E) w x) ∧
    ¬truth d f (.possible Z) w x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨u,y,e,hy⟩
    obtain ⟨v,z,t,hz⟩ := h.1 u (.sub A (.possible E)) (by simp [exampleDoc]) y hy
    exact ⟨v,z,e.trans t,hz⟩
  · rintro ⟨u,y,e,hy⟩
    obtain ⟨v,z,t,hz⟩ := h.1 u (.sub E (.possible A)) (by simp [exampleDoc]) y hy
    exact ⟨v,z,e.trans t,hz⟩
  · rintro ⟨u,y,_,hy⟩
    exact h.1 u (.sub Z .bot) (by simp [exampleDoc]) y hy

variable (d : Directory)

theorem two_others : Ask.answer exampleDoc d
    (.instanceOf a (two (.both other (.necessary (.possible E))))) := by
  intro f h
  have g := h.2 (.member (.inl a) (two (.both A other))) (by simp [exampleDoc])
  simp only [Fact.holds,two,truth,Comparison.holds] at g ⊢
  refine count_mono ?_ g
  rintro y ⟨edge,hy,diff⟩
  refine ⟨edge,diff,?_⟩
  intro w z e
  exact ((vectors h w z).1).mp ⟨f.point,y,e.symm,hy⟩

theorem two_necessary : Ask.answer exampleDoc d
    (.instanceOf a (two (.necessary (.possible E)))) := by
  intro f h
  have g := two_others d f h
  simp only [two,truth,Comparison.holds] at g ⊢
  refine count_mono ?_ g
  exact fun _ hx => ⟨hx.1,hx.2.2⟩

abbrev Obj := Option (Bool × Fin 2)

/-- With extra = false there is one active pair. With extra = true a
second pair has the opposite schedule. The name a denotes none. -/
def schedule (extra : Bool) : Frame s d.map where
  World := Bool
  loc w := {
    Obj := Obj, inhabited := ⟨none⟩, name := fun _ => none,
    atom := fun i x => ∃ k j, x = some (k,j) ∧ (k = false ∨ extra = true) ∧
      ((i = 0 ∧ w = k) ∨ (i = 1 ∧ w ≠ k)),
    edges := fun _ x y => x = none ∧ ∃ k j, y = some (k,j) ∧ (k = false ∨ extra = true),
    row := fun _ _ _ => False, bottom := fun _ _ => id }
  ID := Obj
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl
  point := false

theorem model (extra : Bool) : exampleDoc.models d (schedule d extra) := by
  constructor
  · intro w k hk
    simp only [exampleDoc,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · simp [Law.holds]
      rintro x ⟨b,j,rfl,_,(⟨_,e⟩|⟨u,_⟩)⟩ ht
      · simp [truth,E,schedule,e] at ht
      · contradiction
    · rintro x ⟨b,j,rfl,g,_⟩
      exact ⟨!b,some (b,j),rfl,b,j,rfl,g,.inr ⟨rfl,by cases b <;> decide⟩⟩
    · rintro x ⟨b,j,rfl,g,_⟩
      exact ⟨b,some (b,j),rfl,b,j,rfl,g,.inl ⟨rfl,rfl⟩⟩
    · simp [Law.holds,C,truth,schedule]
    · simp [Law.holds,Z,truth,schedule]
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    refine ⟨fun j => some (false,j),fun j => ?_,fun i j e => ?_⟩
    · refine ⟨⟨rfl,false,j,rfl,.inl rfl⟩,⟨false,j,rfl,.inl rfl,.inl ⟨rfl,rfl⟩⟩,?_⟩
      simp [other,truth,schedule]
    · exact (Prod.mk.inj (Option.some.inj e)).2

theorem compatible : ∃ f, exampleDoc.models d f ∧
    truth d f (two E) f.point ((f.loc f.point).rigid a) := by
  refine ⟨_,model d true,fun j => some (true,j),fun j => ?_,fun i j e => ?_⟩
  · exact ⟨⟨rfl,true,j,rfl,.inr rfl⟩,true,j,rfl,.inr rfl,.inr ⟨rfl,Bool.noConfusion⟩⟩
  · exact (Prod.mk.inj (Option.some.inj e)).2

theorem unforced : ¬Ask.answer exampleDoc d (.instanceOf a (two E)) := by
  intro h
  obtain ⟨g,hg,_⟩ := h _ (model d false)
  obtain ⟨_,he⟩ := hg ⟨0,by decide⟩
  simp [E,truth,schedule] at he

end ModalDL.Examples.Successors
