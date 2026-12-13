import ModalDL.OWL.Program

namespace ModalDL.OWL
open DL Time Roles Decision FunctionProblem Prog

abbrev Directories := D → Directory
def interpretation (d : Directories) : Datatypes := fun x => (d x).map

structure InputFile where
  schema : D
  sig : Sig
  document : Document sig
  bank : Option (Bank (Role sig))

namespace InputFile
variable (f : InputFile) (d : Directories)

def code := packCode Enc.oldBank f.bank (Code.document f.document)
def consistent := Ask.consistency.answer f.document (d f.schema)
def supplied (l : Level) := ready l (source (f.document.laws.flatMap Law.roles)) f.bank

theorem read_correct {l} (g : f.supplied l) {p : Prog} {x}
    (h : p.run x = f.code) : (Builder.readDoc l p).run x = Code.document f.document := by
  unfold supplied at g
  unfold code at h
  cases e : f.bank <;> rw [e] at h g <;> cases l <;>
    first | contradiction | rw [Builder.readDoc,run_left,h]; rfl | exact h

theorem retain_correct {l} (g : f.supplied l) {p b : Prog} {x y}
    (e : p.run x = y) (h : b.run x = f.code.right) :
    (Builder.retain l p b).run x = packCode Enc.oldBank f.bank y := by
  unfold supplied at g
  unfold code at h
  cases z : f.bank <;> rw [z] at h g <;> cases l <;>
    first | contradiction | exact e | rw [Builder.retain,run_both,e,h]; rfl

end InputFile

structure Problem extends InputFile where
  ask : Ask sig

namespace Problem
variable (r : Problem) (d : Directories)

def code := D.pair r.schema (.pair r.toInputFile.code (Code.question r.ask))
def legal (l : Level) (k : Kind) :=
  r.ask.kind = k ∧ admissible r.document (r.ask.roots r.document) ∧ r.supplied l
def answer := r.ask.answer r.document (d r.schema)
def compile : Request := ⟨r.schema,r.sig,r.ask.ontology r.document,r.ask.question r.document,r.bank⟩

theorem correct : r.compile.answer (interpretation d) ↔ r.answer d :=
  r.ask.correct r.document (d r.schema)

theorem consistent_iff :
    r.compile.ontology.consistent (interpretation d r.schema) ↔ r.consistent d :=
  r.ask.consistent_iff r.document (d r.schema)

theorem profile {l k} (h : r.legal l k) : r.compile.legal l k :=
  ⟨(r.ask.translate_kind _).trans h.1,r.ask.profile r.document h.2.1,h.2.2⟩

theorem run {l k} (h : r.legal l k) :
    (Builder.decide l k).run r.code = r.compile.code := by
  let src := copy.right.left
  let arg := copy.right.right
  let doc := Builder.readDoc l src
  let t := r.ask.tab r.document
  have file : doc.run r.code = Code.document r.document := r.read_correct h.2.2 rfl
  have a : arg.run r.code = Code.question r.ask := rfl
  have rows : (Builder.makePool
      (append (Builder.roots doc) (Builder.extra arg r.ask.kind))).run r.code =
      D.seq Code.concept t :=
    Builder.makePool_eval (app_eval (Builder.roots_eval _ file) (Builder.extra_eval _ a))
  rw [← h.1,Builder.decide,run_save,rows,run_both,run_both]
  refine Compiler.pair_congr rfl (Compiler.pair_congr (r.retain_correct h.2.2 ?_ rfl) ?_)
  · rw [run_after,run_both,run_outer,file,run_current,Builder.normalize_eval]; rfl
  · exact Builder.query_eval _ t rfl rfl

end Problem

def decision (d : Directories) (l : Level) (k : Kind) : Decision :=
  ⟨Problem,Problem.code,fun r => r.legal l k,fun r => r.answer d⟩

def witness (d : Directories) (l : Level) (k : Kind) : Decision :=
  {decision d l k with yes := fun r => k.witness (r.answer d)}

def promised (d : Directories) (l : Level) (k : Kind) :=
  (decision d l k).restrict (fun r => r.consistent d)

def promisedWitness (d : Directories) (l : Level) (k : Kind) :=
  (witness d l k).restrict (fun r => r.consistent d)

theorem normalize (d : Directories) (l k) :
    (witness d l k).Reduces (witnessProblem (interpretation d) l k) := by
  refine ⟨Builder.decide l k,?_⟩
  intro r h
  exact ⟨r.compile,r.profile h,r.run h,iff_of_eq (congrArg k.witness (propext (r.correct d).symm))⟩

theorem upper (d : Directories) (l k) :
    (witness d l k).Reduces (ordinary (interpretation d) l) :=
  (normalize d l k).trans (Time.upper _ l k)

theorem upper_consistent (d : Directories) (l k) :
    (promisedWitness d l k).Reduces (ordinary (interpretation d) l) :=
  (Decision.strengthen _).trans (upper d l k)

theorem reduce_cost (d : Directories) (l k) :
    ∃ f : Prog, ∃ p, Polynomial p ∧ ∀ r : Problem, r.legal l k → ∃ a : OrdinaryInput,
      (ordinary (interpretation d) l).legal a ∧
      f.run r.code = (ordinary (interpretation d) l).code a ∧
      (k.witness (r.answer d) ↔ Target.Consistent (d a.schema).map a.theory) ∧
      f.time r.code ≤ p r.code.mass ∧ (f.run r.code).mass ≤ p r.code.mass := by
  obtain ⟨f,h⟩ := upper d l k
  refine ⟨f,_,f.poly,?_⟩
  intro r g
  obtain ⟨a,v,e,z⟩ := h r g
  exact ⟨a,v,e,z,(f.bounded _).2,(f.bounded _).1⟩

end ModalDL.OWL
