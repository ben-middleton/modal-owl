import ModalDL.Stack.Reduce
import ModalDL.OWL.Complexity

/-!
No premise about ordinary description logic is needed here. Every
time-bounded nondeterministic finite-stack machine gives the required
polynomial many-one and metric reductions.
-/
namespace ModalDL.Stack
open Time Decision FunctionProblem

def Hard (l : Level) (P : Decision) :=
  ∀ L, Within l L → (language L).Reduces P

def CoHard (l : Level) (P : Decision) :=
  ∀ L : D → Prop, Within l (fun x => ¬L x) → (language L).Reduces P

def ParallelHard (l : Level) (P : FunctionProblem) :=
  ∀ L, Within l L → ∀ f pre post, (total f).computes pre post L → (total f).Metric P

structure LowerBounds (d : OWL.Directories) (l : Level) : Prop where
  consistency : Hard l (OWL.decision d l .consistency)
  satisfiability : Hard l (OWL.decision d l .satisfiability)
  instanceOf : CoHard l (OWL.decision d l .instanceOf)
  subclass : CoHard l (OWL.decision d l .subclass)
  classification : ParallelHard l (OWL.hierarchy d l)
  promised_sat : Hard l (OWL.promised d l .satisfiability)
  promised_instance : CoHard l (OWL.promised d l .instanceOf)
  promised_subclass : CoHard l (OWL.promised d l .subclass)
  promised_classification : ParallelHard l (OWL.consistentHierarchy d l)

theorem complement {l} {P : Decision} (h : Hard l P.complement) : CoHard l P := by
  intro L g
  obtain ⟨f,p⟩ := h (fun x => ¬L x) g
  refine ⟨f,?_⟩
  intro x hx
  obtain ⟨y,hy,k,a⟩ := p x hx
  exact ⟨y,hy,k,by simpa [Decision.complement,language] using not_congr a⟩

theorem lower (d : OWL.Directories) (l : Level) : LowerBounds d l := by
  have h (k) : Hard l (OWL.witness d l k) := fun _ g =>
    (reduces g).trans (OWL.lower d l k)
  have e (k) (a : k ≠ Kind.consistency) : Hard l (OWL.promisedWitness d l k) :=
    fun _ g => (reduces g).trans (OWL.lower_consistent d l k a)
  exact {
    consistency := h .consistency
    satisfiability := h .satisfiability
    instanceOf := complement (h .instanceOf)
    subclass := complement (h .subclass)
    classification := fun _ g _ _ _ k =>
      (batch_metric (reduces g) k).trans (OWL.hierarchy_lower d l).1
    promised_sat := e .satisfiability (by decide)
    promised_instance := complement (e .instanceOf (by decide))
    promised_subclass := complement (e .subclass (by decide))
    promised_classification := fun _ g _ _ _ k =>
      (batch_metric (reduces g) k).trans (OWL.hierarchy_lower d l).2
  }

end ModalDL.Stack
