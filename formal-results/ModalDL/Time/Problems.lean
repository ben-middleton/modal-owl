import ModalDL.Time.Towers

/-! The ordinary results being transferred concern only an ordinary
consistency problem and an ordinary object-only satisfiability problem.
The source and target of a reduction share the entire coded datatype
directory. A single fixed map is a special case. -/
namespace ModalDL.Time
open DL Roles
abbrev Datatypes := D → DataMap

variable {s : Sig} {A : Type}

def ready (l : Level) (R : Rules A) (b : Option (Bank A)) : Prop :=
  match l,b with
  | .double, none => True
  | .single, some z => z.correct R
  | _, _ => False

def packCode (f : Bank A → D) (b : Option (Bank A)) (x : D) :=
  match b with
  | none => x
  | some z => D.pair x (f z)

structure OrdinaryInput where
  schema : D
  sig : Sig
  m : Nat
  theory : Target.Theory sig m
  bank : Option (Bank (Node sig m))

def ordinary (d : Datatypes) (l : Level) : Decision where
  Input := OrdinaryInput
  code o := .pair o.schema (packCode Enc.newBank o.bank (Enc.theory o.theory))
  legal o := OrdinaryProfile o.theory ∧ ready l (target o.theory) o.bank
  yes o := Target.Consistent (d o.schema) o.theory

def hardInputs (l : Level) : Decision where
  Input := Lower.Seed
  code := Enc.seed
  legal t := t.valid ∧ (l = .single → t.roles = [])
  yes := Lower.Seed.positive

inductive Kind | consistency | satisfiability | instanceOf | subclass
deriving DecidableEq

inductive Question (s : Sig)
  | consistency
  | satisfiability (c : Expr s)
  | instanceOf (a : Fin s.names) (c : Expr s)
  | subclass (c e : Expr s)

namespace Question
def kind : Question s → Kind
  | .consistency => .consistency
  | .satisfiability .. => .satisfiability
  | .instanceOf .. => .instanceOf
  | .subclass .. => .subclass

def code : Question s → D
  | .consistency => .num 0
  | .satisfiability c => Enc.expr c
  | .instanceOf i c => .pair (Enc.fin i) (Enc.expr c)
  | .subclass c e => .pair (Enc.expr c) (Enc.expr e)

def answer (o : Ontology s) (d : DataMap) : Question s → Prop
  | .consistency => o.consistent d
  | .satisfiability c => o.satisfiable d c
  | .instanceOf a c => o.instanceOf d a c
  | .subclass c e => o.subclass d c e

def test (o : Ontology s) : Question s → Input s
  | .consistency => o.input
  | .satisfiability c => o.actual c
  | .instanceOf a c => o.counter a c
  | .subclass c e => o.outside c e

theorem roles (o : Ontology s) (q : Question s) : (q.test o).roles = o.input.roles := by
  cases q <;> rfl

end Question

def Kind.witness : Kind → Prop → Prop
  | .consistency | .satisfiability => id
  | .instanceOf | .subclass => Not

theorem Question.witness (o : Ontology s) (d : DataMap) (q : Question s) :
    q.kind.witness (q.answer o d) ↔ Holds (q.test o) d := by
  cases q with
  | consistency => exact (o.consistency_test d).symm
  | satisfiability c => exact (o.satisfiability_test d c).symm
  | instanceOf a c => exact (o.instance_test d a c).symm
  | subclass c e => exact (o.subsumption_test d c e).symm

structure Request where
  schema : D
  sig : Sig
  ontology : Ontology sig
  question : Question sig
  bank : Option (Bank (Role sig))

namespace Request
variable (r : Request)
def test := r.question.test r.ontology
def code := D.pair r.schema
  (.pair (packCode Enc.oldBank r.bank (Enc.input r.ontology.input)) r.question.code)
def answer (d : Datatypes) := r.question.answer r.ontology (d r.schema)
def legal (l : Level) (k : Kind) :=
  r.question.kind = k ∧ Profile r.test ∧ ready l (source r.ontology.input.roles) r.bank

def translate : OrdinaryInput where
  schema := r.schema
  sig := r.sig
  m := (table r.test).length
  theory := Target.reduce r.test
  bank := r.bank.map Bank.lift

theorem profile {l k} (h : r.legal l k) (d : Datatypes) :
    (ordinary d l).legal r.translate := by
  refine ⟨reduce_profile h.2.1,?_⟩
  have a := h.2.2
  rw [← r.question.roles r.ontology] at a
  change ready l (target (Target.reduce r.test)) (r.bank.map Bank.lift)
  cases e : r.bank <;> rw [e] at a <;> cases l
  · contradiction
  · trivial
  · exact Bank.lift_correct _ r.test a
  · contradiction

theorem correct (d : Datatypes) {l k} (h : r.legal l k) :
    k.witness (r.answer d) ↔ (ordinary d l).yes r.translate :=
  h.1 ▸ (r.question.witness r.ontology (d r.schema)).trans
    (Target.reduce_correct r.test (d r.schema))

end Request

def problem (d : Datatypes) (l : Level) (k : Kind) : Decision where
  Input := Request
  code := Request.code
  legal r := r.legal l k
  yes r := r.answer d

def witnessProblem (d : Datatypes) (l : Level) (k : Kind) : Decision :=
  {problem d l k with yes := fun r => k.witness (r.answer d)}

def onConsistent (d : Datatypes) (l : Level) (k : Kind) : Decision :=
  (problem d l k).restrict (fun r => r.ontology.consistent (d r.schema))

def consistentWitness (d : Datatypes) (l : Level) (k : Kind) : Decision :=
  (witnessProblem d l k).restrict (fun r => r.ontology.consistent (d r.schema))

end ModalDL.Time
