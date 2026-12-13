import ModalDL.Time.Single

/-!
Combined decision complexity. The only imported complexity facts in
this transfer are about ordinary, nonmodal decision problems. They are
hypotheses of the theorems and never introduced as Lean axioms.
-/
namespace ModalDL.Time
open Decision
variable {d : Datatypes} {l : Level}

/-- The ordinary upper bound may depend on the datatype presentation.
The object-only lower bound is independent of the data map. -/
structure OrdinaryBounds (d : Datatypes) (l : Level) : Prop where
  upper : Member l (ordinary d l)
  lower : Hard l (hardInputs l)

theorem model_complete (h : OrdinaryBounds d l) (k : Kind) :
    Complete l (witnessProblem d l k) :=
  ⟨h.upper.pull (upper d l k),h.lower.push (lower d l k)⟩

theorem consistent_complete (h : OrdinaryBounds d l) (k : Kind) (g : k ≠ .consistency) :
    Complete l (consistentWitness d l k) :=
  ⟨h.upper.pull (upper_consistent d l k),h.lower.push (lower_consistent d l k g)⟩

structure DecisionBounds (d : Datatypes) (l : Level) : Prop where
  consistency : Complete l (problem d l .consistency)
  satisfiability : Complete l (problem d l .satisfiability)
  instanceOf : CoComplete l (problem d l .instanceOf)
  subclass : CoComplete l (problem d l .subclass)
  consistent_sat : Complete l (onConsistent d l .satisfiability)
  consistent_instance : CoComplete l (onConsistent d l .instanceOf)
  consistent_subclass : CoComplete l (onConsistent d l .subclass)

theorem decisions (h : OrdinaryBounds d l) : DecisionBounds d l where
  consistency := model_complete h .consistency
  satisfiability := model_complete h .satisfiability
  instanceOf := co_iff.mpr (model_complete h .instanceOf)
  subclass := co_iff.mpr (model_complete h .subclass)
  consistent_sat := consistent_complete h .satisfiability (by decide)
  consistent_instance := co_iff.mpr (consistent_complete h .instanceOf (by decide))
  consistent_subclass := co_iff.mpr (consistent_complete h .subclass (by decide))

theorem nexp (upper : Member .single (ordinary d .single))
    (lower : Hard .single (hardInputs .single)) : DecisionBounds d .single :=
  decisions ⟨upper,lower⟩

theorem n2exp (upper : Member .double (ordinary d .double))
    (lower : Hard .double (hardInputs .double)) : DecisionBounds d .double :=
  decisions ⟨upper,lower⟩

end ModalDL.Time
