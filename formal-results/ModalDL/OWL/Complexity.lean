import ModalDL.OWL.Lower

/-!
Combined complexity, starting with decoded OWL expressions and laws.
Each upper and lower reduction is a deterministic polynomial program.
The two nonmodal premises are parameters, so the modal result transfers
to any fixed or coded datatype directory with the stated ordinary bound.
-/
namespace ModalDL.OWL
open Time Decision FunctionProblem
variable {d : Directories} {l : Level}

structure Bounds (d : Directories) (l : Level) : Prop where
  consistency : Complete l (decision d l .consistency)
  satisfiability : Complete l (decision d l .satisfiability)
  instanceOf : CoComplete l (decision d l .instanceOf)
  subclass : CoComplete l (decision d l .subclass)
  hierarchy : ParallelComplete l (hierarchy d l)
  promised_sat : Complete l (promised d l .satisfiability)
  promised_instance : CoComplete l (promised d l .instanceOf)
  promised_subclass : CoComplete l (promised d l .subclass)
  promised_hierarchy : ParallelComplete l (consistentHierarchy d l)

theorem complexity (g : OrdinaryBounds (interpretation d) l) : Bounds d l := by
  have full (k) : Complete l (witness d l k) :=
    ⟨g.upper.pull (upper d l k),g.lower.push (lower d l k)⟩
  have valid (k) (e : k ≠ .consistency) : Complete l (promisedWitness d l k) :=
    ⟨g.upper.pull (upper_consistent d l k),g.lower.push (lower_consistent d l k e)⟩
  have u := Time.hierarchy_upper g.upper
  have b := batch_hard g.lower
  exact {
    consistency := full .consistency
    satisfiability := full .satisfiability
    instanceOf := co_iff.mpr (full .instanceOf)
    subclass := co_iff.mpr (full .subclass)
    hierarchy := ⟨u.1.pull (hierarchy_upper d l).1,b.push (hierarchy_lower d l).1⟩
    promised_sat := valid .satisfiability (by decide)
    promised_instance := co_iff.mpr (valid .instanceOf (by decide))
    promised_subclass := co_iff.mpr (valid .subclass (by decide))
    promised_hierarchy := ⟨u.2.pull (hierarchy_upper d l).2,b.push (hierarchy_lower d l).2⟩
  }

/-- With explicit correct automata, counting their length. -/
theorem nexp (ordinaryUpper : Member .single (ordinary (interpretation d) .single))
    (ordinaryHard : Hard .single (hardInputs .single)) : Bounds d .single :=
  complexity ⟨ordinaryUpper,ordinaryHard⟩

/-- With regular role inclusions given succinctly as chains. -/
theorem n2exp (ordinaryUpper : Member .double (ordinary (interpretation d) .double))
    (ordinaryHard : Hard .double (hardInputs .double)) : Bounds d .double :=
  complexity ⟨ordinaryUpper,ordinaryHard⟩

end ModalDL.OWL
