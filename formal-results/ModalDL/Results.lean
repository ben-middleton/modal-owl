import ModalDL.Transducer.Classes
import ModalDL.OWL.Algorithm
import ModalDL.OWL.FullHierarchy

/-! Main results for the paper, using only finite-control machines in
the resource classes. Full classification takes a decoded logical
document without a separate list of requested names. -/
namespace ModalDL.Results
open Time OWL OWL.AllClasses Transducer

/-- All four decisions and the full explicit preorder. For an entailment
question completeness applies to the existence of a countermodel. -/
structure Table (l : Level) (ask : Kind → Decision) (order : FunctionProblem) : Prop where
  consistency : complete l (ask .consistency)
  satisfiability : complete l (ask .satisfiability)
  counterinstance : complete l (ask .instanceOf).complement
  countersubclass : complete l (ask .subclass).complement
  hierarchy : fpComplete l order

structure Promised (l : Level) (ask : Kind → Decision) (order : FunctionProblem) : Prop where
  satisfiability : complete l (ask .satisfiability)
  counterinstance : complete l (ask .instanceOf).complement
  countersubclass : complete l (ask .subclass).complement
  hierarchy : fpComplete l order

variable (d : Directories)

/-- Explicit automata at the single level and a regular hierarchy
alone at the double level. -/
theorem combined (a : member .single (Certificate.capacity (interpretation d))) (l : Level) :
    Table l (OWL.decision d l) (full d (profile l)) ∧
    Promised l (promised d l) (full d (fun f => profile l f ∧ f.consistent d)) := by
  have z := OWL.complexity (ordinary_bounds (membership.mpr a) l)
  have p := AllClasses.complete z
  exact ⟨⟨complete_iff.mp z.consistency,complete_iff.mp z.satisfiability,
    complete_iff.mp (Decision.co_iff.mp z.instanceOf),complete_iff.mp (Decision.co_iff.mp z.subclass),
    fp_iff.mp p.1⟩,⟨complete_iff.mp z.promised_sat,complete_iff.mp (Decision.co_iff.mp z.promised_instance),
    complete_iff.mp (Decision.co_iff.mp z.promised_subclass),fp_iff.mp p.2⟩⟩

/-- No assumption on any datatype or nonmodal decision problem. -/
theorem objects (l : Level) :
    Table l (ObjectOnly.decision d l false) (full d (objectProfile d l false)) ∧
    Promised l (ObjectOnly.decision d l true) (full d (objectProfile d l true)) := by
  have z := ObjectOnly.complexity d l
  exact ⟨⟨complete_iff.mp z.consistency,complete_iff.mp (z.satisfiability _),
    complete_iff.mp (Decision.co_iff.mp (z.instanceOf _)),
    complete_iff.mp (Decision.co_iff.mp (z.subclass _)),fp_iff.mp (AllClasses.objects ..)⟩,
    ⟨complete_iff.mp (z.satisfiability _),complete_iff.mp (Decision.co_iff.mp (z.instanceOf _)),
    complete_iff.mp (Decision.co_iff.mp (z.subclass _)),fp_iff.mp (AllClasses.objects ..)⟩⟩

def Small (P : Short.Family) :=
  Table .single (Short.decision P d false) (full d (family d P false)) ∧
  Promised .single (Short.decision P d true) (full d (family d P true))

theorem small {P} (p : Short.Presentation P) (z : Short.Bounds P d) : Small d P :=
  ⟨⟨complete_iff.mp z.consistency,complete_iff.mp (z.satisfiability _),
    complete_iff.mp (Decision.co_iff.mp (z.instanceOf _)),
    complete_iff.mp (Decision.co_iff.mp (z.subclass _)),fp_iff.mp (polynomial p z _)⟩,
    ⟨complete_iff.mp (z.satisfiability _),complete_iff.mp (Decision.co_iff.mp (z.instanceOf _)),
    complete_iff.mp (Decision.co_iff.mp (z.subclass _)),fp_iff.mp (polynomial p z _)⟩⟩

theorem polynomial_roles {P} (p : Short.Presentation P)
    (a : member .single (Certificate.capacity (interpretation d))) : Small d P :=
  small d p (Short.polynomial p (membership.mpr a))

theorem polynomial_objects {P} (p : Short.Presentation P) : Small d (Short.objects P) :=
  small d p.objects (Short.object_only p d)

theorem chainless : Small d (Short.objects Short.chainless) :=
  polynomial_objects d Short.presentation

theorem numeric (l : Level) :
    Table l (OWL.decision Numeric.directory l) (full Numeric.directory (profile l)) :=
  (combined Numeric.directory (membership.mp Numeric.directory_member) l).1

end ModalDL.Results
