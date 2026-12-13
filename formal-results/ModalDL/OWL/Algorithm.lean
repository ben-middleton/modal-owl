import ModalDL.Time.Search
import ModalDL.Data.Objects

namespace ModalDL.OWL
open Time Decision FunctionProblem

/-- Finite data for a total decision algorithm on codes. -/
structure Algorithm where
  model : Search
  membership : Search
  sat : Search
  inclusion : Search
  classify : BatchSearch

namespace Algorithm
def answer (a : Algorithm) (k : Kind) (x : D) : Bool :=
  match k with
  | .consistency => a.model.run x
  | .satisfiability => a.sat.run x
  | .instanceOf => !(a.membership.run x)
  | .subclass => !(a.inclusion.run x)

def Correct (a : Algorithm) (d : Directories) (l : Level) :=
  (∀ k, Solves (decision d l k) (a.answer k)) ∧
  ∀ h : Vocabulary, h.legal l → a.classify.run h.code=h.matrix d

def ObjectCorrect (a : Algorithm) (l : Level) :=
  ∀ d : Directories, (∀ k, Solves (ObjectOnly.decision d l false k) (a.answer k)) ∧
    ∀ h : Vocabulary, h.legal l → h.sig.props=0 → a.classify.run h.code=h.matrix d

theorem exists_of_bounds {d l} (h : Bounds d l) : ∃ a : Algorithm, a.Correct d l := by
  obtain ⟨m,_,a⟩ := h.consistency.1.search
  obtain ⟨s,_,b⟩ := h.satisfiability.1.search
  obtain ⟨i,_,c⟩ := CoMember.search h.instanceOf.1
  obtain ⟨r,_,e⟩ := CoMember.search h.subclass.1
  obtain ⟨v,_,f⟩ := h.hierarchy.1.search
  refine ⟨⟨m,i,s,r,v⟩,?_,f⟩
  rintro (_|_|_|_)
  · exact a
  · exact b
  · exact c
  · exact e

theorem exists_algorithm {d : Directories}
    (g : Member .single (Certificate.capacity (interpretation d))) (l : Level) :
    ∃ a : Algorithm, a.Correct d l :=
  exists_of_bounds (complexity (ordinary_bounds g l))

theorem objects (l : Level) : ∃ a : Algorithm, a.ObjectCorrect l := by
  obtain ⟨a,h,j⟩ := exists_algorithm Numeric.directory_member l
  refine ⟨a,fun d => ⟨?_,?_⟩⟩
  · intro k r g
    exact (h k r g.1).trans (ObjectOnly.answer g.2.1 r.document r.ask _ _)
  · intro r g e
    exact (j r g).trans (ObjectOnly.matrix _ e _ _)

end Algorithm
end ModalDL.OWL
