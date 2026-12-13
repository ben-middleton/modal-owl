import ModalDL.Short.Emit
import ModalDL.Data.Objects

/-! The automata need not be part of the input. Any class of
documents with a polynomial constructor and containing the hard
object fragment inherits both classification and decision bounds. -/
namespace ModalDL.Short
open Time Prog Decision FunctionProblem OWL DL Roles

abbrev Family := ∀ s : Sig, Document s → Prop

structure Presentation (P : Family) : Prop where
  compile : ∃ p : Prog, ∀ s (o : Document s), P s o →
    ∃ b : Bank (Role s), b.correct (source (o.laws.flatMap Law.roles)) ∧
      p.run (Code.document o)=Enc.oldBank b
  contains : ∀ s (o : Document s), s.props=0 → o.laws.flatMap Law.roles=[] → P s o

def chainless : Family := fun _ o => Short (o.laws.flatMap Law.roles)
def objects (P : Family) : Family := fun s o => P s o ∧ s.props=0

theorem presentation : Presentation chainless where
  compile := ⟨Emit.generate,fun _ o h => ⟨_,correct h,Emit.generate_eval o⟩⟩
  contains := by
    intro s o _ e
    unfold chainless Short
    simp [e,source]

theorem Presentation.objects {P : Family} (h : Presentation P) : Presentation (objects P) := by
  obtain ⟨p,k⟩ := h.compile
  exact ⟨⟨p,fun s o g => k s o g.1⟩,fun s o a b => ⟨h.contains s o a b,a⟩⟩

def decision (P : Family) (d : Directories) (b : Bool) (k : Kind) : Decision :=
  ⟨OWL.Problem,OWL.Problem.code,
    fun r => r.legal .double k ∧ P r.sig r.document ∧ (b=true → r.consistent d),
    fun r => r.answer d⟩

def witness (P : Family) (d : Directories) (b : Bool) (k : Kind) : Decision :=
  {decision P d b k with yes := fun r => k.witness (r.answer d)}

noncomputable def hierarchy (P : Family) (d : Directories) (b : Bool) : FunctionProblem :=
  ⟨Vocabulary,Vocabulary.code,
    fun h => h.legal .double ∧ P h.sig h.document ∧ (b=true → h.consistent d),
    fun h => h.matrix d⟩

def Compatible (P : Family) (d e : Directories) :=
  ∀ s (o : Document s), P s o → ∀ (q : Ask s) u, q.answer o (d u) ↔ q.answer o (e u)

theorem Compatible.self (P : Family) (d : Directories) : Compatible P d d :=
  fun _ _ _ _ _ => Iff.rfl

theorem Compatible.objects (P : Family) (d e : Directories) : Compatible (objects P) d e :=
  fun _ o h q _ => ObjectOnly.answer h.2 o q _ _

def attach (p doc : Prog) := both doc (after p doc)
def ask (p : Prog) :=
  both copy.left (both (attach p copy.right.left) copy.right.right)
def matrix (p : Prog) :=
  both (both copy.left.left (attach p copy.left.right)) copy.right

variable {P : Family} {d e : Directories} {b : Bool}

theorem reduce (h : Presentation P) (g : Compatible P d e) (k : Kind) :
    (witness P d b k).Reduces (OWL.witness e .single k) := by
  obtain ⟨p,w⟩ := h.compile
  refine ⟨ask p,?_⟩
  rintro ⟨⟨u,s,o,_|z⟩,q⟩ ⟨⟨a,t,j⟩,m,_⟩
  · obtain ⟨c,v,l⟩ := w s o m
    refine ⟨⟨⟨u,s,o,some c⟩,q⟩,⟨a,t,v⟩,?_,
      iff_of_eq (congrArg k.witness (propext (g s o m q u)))⟩
    exact congrArg (fun y => D.pair u (.pair (.pair (Code.document o) y) (Code.question q))) l
  · contradiction

theorem groups (h : Presentation P) (g : Compatible P d e) :
    (hierarchy P d b).Metric (OWL.hierarchy e .single) := by
  obtain ⟨p,w⟩ := h.compile
  refine ⟨matrix p,copy.right,?_⟩
  rintro ⟨⟨u,s,o,_|z⟩,names⟩ ⟨⟨a,j⟩,m,_⟩
  · obtain ⟨c,v,l⟩ := w s o m
    let y : Vocabulary := ⟨⟨u,s,o,some c⟩,names⟩
    refine ⟨y,⟨a,v⟩,?_,?_⟩
    · exact congrArg (fun t => D.pair (.pair u (.pair (Code.document o) t)) (.seq .num names)) l
    · refine congrArg (fun f => D.seq f y.asks) (funext fun z => congrArg bit (propext ?_))
      exact (g s o m (.subclass (.atom z.1) (.atom z.2)) u).symm
  · contradiction

end ModalDL.Short
