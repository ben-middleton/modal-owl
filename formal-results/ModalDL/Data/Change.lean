import ModalDL.Data.Capacity
import ModalDL.OWL.Hierarchy

/-! Independence of the datatype directory when there are no named
data properties. Even the built-in empty property is permitted in
tests. All its rows are empty. -/
namespace ModalDL.ObjectOnly
open DL Time OWL Balance

variable {s : Sig} {d e : DataMap}

def clear (e : DataMap) (l : Local s d) : Local s e where
  Obj := l.Obj
  inhabited := l.inhabited
  name := l.name
  atom := l.atom
  edges := l.edges
  row _ _ _ := False
  bottom _ _ := id

def changeMap (e : DataMap) (f : Frame s d) : Frame s e where
  World := f.World
  loc w := clear e (f.loc w)
  ID := f.ID
  id := f.id
  inj := f.inj
  rigid := f.rigid
  point := f.point

theorem empty (h : s.props=0) (l : Local s d) (x : l.Obj) (a : Test s) :
    a.holds d (l.row x) ↔ a.k=0 := by
  have no : a.prop=none := by
    cases a.prop with
    | none => rfl
    | some i => have := i.isLt; omega
  refine ⟨?_,fun k => by rw [Test.holds,k]; exact zero_count _⟩
  rintro ⟨z,g,_⟩
  apply Classical.byContradiction
  intro k
  have p := (g ⟨0,by omega⟩).1
  rw [no] at p
  exact l.bottom _ _ p

theorem truth (h : s.props=0) (e : DataMap) (f : Frame s d) (a : Expr s) (w x) :
    eval (changeMap e f) a w x ↔ eval f a w x := by
  induction a generalizing w x with
  | top | atom | nom | self => exact Iff.rfl
  | label i => exact nomatch i
  | neg a ih => exact not_congr (ih w x)
  | conj a b ih jh => exact and_congr (ih w x) (jh w x)
  | ex r a ih => exact exists_congr (fun y => and_congr Iff.rfl (ih w y))
  | ge k r a ih => exact count_congr _ (fun y => and_congr Iff.rfl (ih w y))
  | data t => exact (empty h _ x t).trans (empty h (f.loc w) x t).symm
  | modal m a ih =>
    cases m with
    | dia => exact exists_congr fun u => exists_congr fun y => and_congr Iff.rfl (ih u y)
    | box => exact forall_congr' fun u => forall_congr' fun y => imp_congr Iff.rfl (ih u y)

theorem transfer_at (h : s.props=0) (e : DataMap) (t : Input s) (f : Frame s d) :
    (Valid t f ∧ ∃ w, Required (view f w) t.there) →
      Valid t (changeMap e f) ∧ ∃ w, Required (view (changeMap e f) w) t.there := by
  rintro ⟨⟨g,u⟩,w,v⟩
  have req (z : f.World) (l : List (Expr s)) (p : Required (view f z) l) :
      Required (view (changeMap e f) z) l := by
    intro a ha
    obtain ⟨x,hx⟩ := p a ha
    exact ⟨x,(truth h e f a z x).mpr hx⟩
  refine ⟨⟨fun z => ?_,req _ _ u⟩,w,req _ _ v⟩
  refine ⟨(g z).roles,?_,?_,?_⟩
  · intro x a _
    cases a <;> intro v r <;> contradiction
  · intro a k x y
    exact (truth h e f _ z _).mpr ((g z).sub a k x ((truth h e f _ z _).mp y))
  · intro k p a b l r o m
    apply (g z).keys k p a b ((truth h e f _ z _).mp l) ((truth h e f _ z _).mp r) o
    intro t ht
    obtain ⟨_,u,_⟩ := m t ht
    contradiction

theorem transfer (h : s.props=0) (e : DataMap) (t : Input s) : Holds t d → Holds t e :=
  fun ⟨f,g⟩ => ⟨_,transfer_at h e t f g⟩

theorem independent (h : s.props=0) (t : Input s) (d e : DataMap) :
    Holds t d ↔ Holds t e := ⟨transfer h _ _,transfer h _ _⟩

theorem answer (h : s.props=0) (o : Document s) (q : Ask s) (d e : Directory) :
    q.answer o d ↔ q.answer o e := by
  have a := independent h ((q.question o).test (q.ontology o)) d.map e.map
  rw [← Question.witness,← Question.witness,q.correct,q.correct,Ask.question,Ask.translate_kind] at a
  cases q <;> simp only [Ask.kind,Kind.witness,id_eq] at a
  all_goals first | exact a | simpa using not_congr a

theorem matrix (r : Vocabulary) (h : r.sig.props=0) (d e : Directories) :
    r.matrix d=r.matrix e := by
  unfold Vocabulary.matrix
  refine congrArg (fun f => D.seq f r.asks) (funext fun z => congrArg bit (propext ?_))
  exact answer h r.document (.subclass (.atom z.1) (.atom z.2)) _ _

end ModalDL.ObjectOnly
