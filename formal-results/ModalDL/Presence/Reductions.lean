import ModalDL.Presence.Encoding
import ModalDL.Presence.Solver
import ModalDL.Results

/-! Reductions in both directions on complete input files. The change
of semantics costs polynomial preprocessing, even with binary numbers,
a datatype directory and a supplied role automaton bank. -/
namespace ModalDL.Presence
open Time Time.Prog DL OWL Decision
variable {P Q : Short.Family} {d e : Directories} {b : Bool} {l : Level}

def unrestricted : Short.Family := fun _ _ => True
def objectOnly : Short.Family := fun s _ => s.props=0

def consistent (f : InputFile) (d : Directories) :=
  answer f.document (d f.schema) .consistency

def decision (P : Short.Family) (d : Directories) (l : Level) (b : Bool) (k : Kind) : Decision :=
  ⟨OWL.Problem,OWL.Problem.code,
    fun r => r.legal l k ∧ P r.sig r.document ∧ (b=true → consistent r.toInputFile d),
    fun r => answer r.document (d r.schema) r.ask⟩

def witness (P : Short.Family) (d : Directories) (l : Level) (b : Bool) (k : Kind) : Decision :=
  {decision P d l b k with yes := fun r => k.witness (answer r.document (d r.schema) r.ask)}

noncomputable def hierarchy (P : Short.Family) (d : Directories) (l : Level) (b : Bool) :
    FunctionProblem :=
  ⟨InputFile,AllClasses.input,fun f => AllClasses.profile l f ∧ P f.sig f.document ∧
    (b=true → consistent f d),fun f => matrix f d⟩

namespace Reduction

def replace (l : Level) (p src : Prog) :=
  Builder.retain l (after p (Builder.readDoc l src)) src.right

theorem run {f : InputFile} (g : f.supplied l) {src x} (h : Prog.run src x = f.code)
    {p y} (k : Prog.run p (Code.document f.document) = y) :
    (replace l p src).run x = packCode Enc.oldBank f.bank y :=
  f.retain_correct g (by rw [run_after,f.read_correct g h,k]) (by rw [run_right,h])

def translate (l : Level) (k : Kind) :=
  both copy.left (both (replace l Program.document copy.right.left)
    (Program.ask copy.right.right k))

def guardFile (f : InputFile) : InputFile := {f with document := compile f.document}
def guarded (r : OWL.Problem) : OWL.Problem := ⟨guardFile r.toInputFile,question r.ask⟩

theorem general (k : Kind) (agree : ∀ s (o : Document s), P s o →
    ∀ (q : Ask s) u, Outer.answer (compile o) (d u) q ↔ Outer.answer (compile o) (e u) q) :
    (witness P d l b k).Reduces (Outer.problem e l k) := by
  refine ⟨translate l k,?_⟩
  intro r h
  obtain ⟨⟨a,g,w⟩,u,_⟩ := h
  refine ⟨guarded r,⟨?_,profile g,?_⟩,?_,iff_of_eq (congrArg k.witness (propext ?_))⟩
  · exact (show (question r.ask).kind = r.ask.kind by cases r.ask <;> rfl).trans a
  · simpa only [guarded,guardFile,InputFile.supplied,roles] using w
  · rw [← a]
    exact Compiler.pair_congr rfl (Compiler.pair_congr (run w rfl (Program.document_eval _))
      (Program.ask_eval r.ask rfl))
  · exact (compile_correct _ _ _).symm.trans (agree _ _ u _ _)

theorem attach (p : Short.Presentation P) (k : Kind) :
    (witness P d .double b k).Reduces (witness P d .single b k) := by
  obtain ⟨a,z⟩ := p.compile
  refine ⟨Short.ask a,?_⟩
  rintro ⟨⟨u,s,o,_|w⟩,q⟩ ⟨⟨j,g,h⟩,v,c⟩
  · obtain ⟨bank,t,r⟩ := z s o v
    refine ⟨⟨⟨u,s,o,some bank⟩,q⟩,⟨⟨j,g,t⟩,v,c⟩,?_,Iff.rfl⟩
    exact congrArg (fun y => D.pair u (.pair (.pair (Code.document o) y) (Code.question q))) r
  · contradiction

def totalFile (f : InputFile) : InputFile := {f with document := persist f.document}

theorem total_supplied {f : InputFile} (g : f.supplied l) : (totalFile f).supplied l := by
  simpa only [totalFile,InputFile.supplied,persist_roles] using g

theorem total_consistent {f : InputFile} (g : f.consistent d) : consistent (totalFile f) d :=
  (persist_correct f.document .consistency _).mpr g

def backward (l : Level) (k : Kind) :=
  both copy.left (both (replace l Program.persistent copy.right.left) (Program.back copy.right.right k))

def internal (P : Short.Family) (d : Directories) (l : Level) (b : Bool) (k : Kind) : Decision :=
  ⟨OWL.Problem,OWL.Problem.code,fun r => r.legal l k ∧ P r.sig r.document ∧
    (b=true → r.consistent d),fun r => k.witness (r.answer d)⟩

theorem recover (k : Kind) (contains : ∀ s (o : Document s), Q s o → P s (persist o)) :
    (internal Q d l b k).Reduces (witness P d l b k) := by
  refine ⟨backward l k,?_⟩
  intro r h
  obtain ⟨⟨a,g,w⟩,u,c⟩ := h
  have kind : (relativeAsk r.ask).kind = r.ask.kind := by cases r.ask <;> rfl
  refine ⟨⟨totalFile r.toInputFile,relativeAsk r.ask⟩,⟨⟨kind.trans a,persist_profile g,total_supplied w⟩,
    contains _ _ u,fun e => total_consistent (c e)⟩,?_,
    iff_of_eq (congrArg k.witness (propext (persist_correct _ _ _).symm))⟩
  rw [←a]
  exact Compiler.pair_congr rfl (Compiler.pair_congr (run w rfl (Program.persistent_eval _))
    (Program.back_eval r.ask rfl))

end Reduction
end ModalDL.Presence
