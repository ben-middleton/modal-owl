import ModalDL.OWL.Profile
import ModalDL.Time.Classification

/-! The same definitions serve the ontology and its query. For
classification, the names in the supplied vocabulary are retained
through the injection of original class names. -/
namespace ModalDL.OWL
open DL Time Roles
variable {s : Sig}

inductive Ask (s : Sig)
  | consistency
  | satisfiability (c : Concept s)
  | instanceOf (a : Fin s.names) (c : Concept s)
  | subclass (c e : Concept s)

namespace Ask

def kind : Ask s → Kind
  | .consistency => .consistency
  | .satisfiability .. => .satisfiability
  | .instanceOf .. => .instanceOf
  | .subclass .. => .subclass

def answer (o : Document s) (d : Directory) : Ask s → Prop
  | .consistency => ∃ f, o.models d f
  | .satisfiability c => ∃ f, o.models d f ∧ ∃ x, truth d f c f.point x
  | .instanceOf a c => ∀ f, o.models d f → truth d f c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∀ f, o.models d f → ∀ w x, truth d f c w x → truth d f e w x

def operands : Ask s → List (Concept s)
  | .consistency => []
  | .satisfiability c | .instanceOf _ c => [c]
  | .subclass c e => [c,e]

def translate (t : Table s) : Ask s → Question s
  | .consistency => .consistency
  | .satisfiability c => .satisfiability (ref t c)
  | .instanceOf a c => .instanceOf a (ref t c)
  | .subclass c e => .subclass (ref t c) (ref t e)

theorem translate_kind (t : Table s) (q : Ask s) : (q.translate t).kind = q.kind := by
  cases q <;> rfl

variable (o : Document s) (d : Directory) (q : Ask s)

def roots := o.roots ++ q.operands
def tab := pool (q.roots o)
def ontology := o.normalize (q.tab o)
def question := q.translate (q.tab o)

theorem incl : ∀ c ∈ o.roots, c ∈ q.roots o := fun _ h => List.mem_append_left _ h

theorem consistent_iff : (q.ontology o).consistent d.map ↔ Ask.consistency.answer o d :=
  o.normalize_correct d (q.incl o)

theorem correct : (q.question o).answer (q.ontology o) d.map ↔ q.answer o d := by
  have add {f : Frame s d.map} (h : o.models d f) :=
    o.extend h (q.incl o)
  have get {f : Frame s d.map} (h : Valid (q.ontology o).input f) :=
    o.recover (q.incl o) h
  have put {f : Frame s d.map} (c) (h : c ∈ q.operands) :=
    extension_ref f (q.tab o) c (root_mem (List.mem_append_right _ h))
  have back {f : Frame s d.map} (h : Valid (q.ontology o).input f) (c) (hc : c ∈ q.operands) :=
    project_ref (rs:=q.roots o) ((o.split _ _).mp h).1 c (root_mem (List.mem_append_right _ hc))
  cases q with
  | consistency => exact consistent_iff o d .consistency
  | satisfiability c =>
    constructor
    · rintro ⟨f,h,x,g⟩
      exact ⟨_,get h,x,(back h c (by simp [operands]) _ _).mp g⟩
    · rintro ⟨f,h,x,g⟩
      exact ⟨_,add h,x,(put (f:=f) c (by simp [operands]) _ _).mpr g⟩
  | instanceOf a c =>
    constructor
    · intro g f h
      exact (put (f:=f) c (by simp [operands]) _ _).mp (g _ (add h))
    · intro g f h
      exact (back h c (by simp [operands]) _ _).mpr (g _ (get h))
  | subclass c e =>
    constructor
    · intro g f h w x h₁
      exact (put (f:=f) e (by simp [operands]) w x).mp
        (g _ (add h) w x ((put (f:=f) c (by simp [operands]) w x).mpr h₁))
    · intro g f h w x h₁
      exact (back h e (by simp [operands]) w x).mpr
        (g _ (get h) w x ((back h c (by simp [operands]) w x).mp h₁))

theorem profile (a : admissible o (q.roots o)) :
    Profile ((q.question o).test (q.ontology o)) := by
  have h : Profile (q.ontology o).input := Document.profile a
  cases q with
  | consistency => exact h
  | satisfiability c => exact add_actual h (c:=ref _ c) (fun _ => trivial)
  | instanceOf a c => exact add_actual h (fun _ => ⟨trivial,trivial⟩)
  | subclass c e => exact add_goal h (c:=ref _ c) (e:=ref _ e) (fun _ => trivial) (fun _ => trivial)

theorem reduction :
    q.kind.witness (q.answer o d) ↔
      Target.Consistent d.map (Target.reduce ((q.question o).test (q.ontology o))) := by
  rw [← Target.reduce_correct,← Question.witness,correct,question,translate_kind]

end Ask

theorem Document.subclass (o : Document s) (d : Directory) (i j) :
    (o.normalize (pool o.roots)).subclass d.map (.atom (original i)) (.atom (original j)) ↔
      Ask.answer o d (.subclass (.atom i) (.atom j)) := by
  constructor
  · intro h f hf w x hx
    let t := pool o.roots
    have g := o.extend hf (rs:=o.roots) (fun _ => id)
    exact (extension_old f t j w x).mp (h _ g w x ((extension_old f t i w x).mpr hx))
  · intro h f hf
    exact h _ (o.recover (fun _ => id) hf)

end ModalDL.OWL
