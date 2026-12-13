import ModalEL.PointedExamples
import ModalDL.OWL.Questions

/-! The same return query on the two pointed semantics. -/
namespace ModalDL.Examples.Return

section EL
open ModalEL ModalEL.Pointed ModalEL.Pointed.Examples

theorem no_return {m} (d : DataMap (vocab.sig m)) :
    ¬Entails ⟨laws, .atom 0, .diamond (.conj (.atom 1) (.diamond (.atom 0)))⟩
      actual .necessary d := by
  intro h
  have hp := h (worlds d) false (actual_model d) false (.inl rfl)
    (((worlds d).loc false).name (.inl ⟨0,Nat.zero_lt_succ 0⟩)) ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨v,_,y,_,adult,u,hu,z,_,child⟩ := hp
  simp [Expr.eval,worlds] at adult child hu
  simp [adult, child] at hu

end EL

open DL OWL

def s : Sig := ⟨1,0,0,0⟩
def p : Fin s.names := ⟨0,by decide⟩
def child : Concept s := .atom 0
def adult : Concept s := .atom 1
def actual : Document s :=
  ⟨[.disjoint [child,adult], .sub child (.possible adult)],[.member (.inl p) child]⟩

variable (d : Directory)

theorem can_return : Ask.answer actual d
    (.subclass child (.possible (.both adult (.possible child)))) := by
  intro f h w x hx
  obtain ⟨u,y,e,hy⟩ := h.1 w (.sub child (.possible adult)) (by simp [actual]) x hx
  exact ⟨u,y,e,hy,w,x,e.symm,hx⟩

theorem necessary_possible : Ask.answer actual d (.instanceOf p (.necessary (.possible child))) := by
  intro f h w x e
  exact ⟨f.point,_,e.symm,h.2 (.member (.inl p) child) (by simp [actual])⟩

/-- One identity, a child at the point and an adult elsewhere. -/
def two : Frame s d.map where
  World := Bool
  loc w := {
    Obj := Unit, inhabited := ⟨()⟩, name := fun _ => (),
    atom := fun i _ => i = 0 ∧ w = false ∨ i = 1 ∧ w = true,
    edges := fun _ _ _ => False, row := fun _ _ _ => False, bottom := fun _ _ => id }
  ID := Unit
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl
  point := false

theorem model : actual.models d (two d) := by
  constructor
  · intro w k hk
    simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · cases w <;> simp [Law.holds,truth,child,adult,two]
    · intro x _
      exact ⟨true,(),rfl,.inr ⟨rfl,rfl⟩⟩
  · simp [actual,Fact.holds,truth,child,two]

theorem contingent : ¬Ask.answer actual d (.instanceOf p (.necessary child)) := by
  intro h
  have hp := h _ (model d) true () rfl
  simp [truth,child,two] at hp

end ModalDL.Examples.Return
