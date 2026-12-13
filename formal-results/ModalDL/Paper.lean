import ModalDL.Automaton.Ordinary
import ModalDL.Stack.Hardness
import ModalDL.Circuit.Time
import ModalDL.Verifier.Upper

/-!
# Combined complexity for decoded OWL

The only directory-dependent hypothesis is for positive answers to
unary datatype capacity queries. Neither a nonmodal description logic
complexity bound nor a hardness or machine simulation theorem is assumed.
See `OWL.Bounds` for the decisions, the named hierarchy and versions
with the promise of a consistent ontology.
-/
namespace ModalDL
open Time Decision

theorem ordinary_bounds {d : Datatypes} (a : Member .single (Certificate.capacity d))
    (l : Level) : OrdinaryBounds d l := by
  refine ⟨?_,Stack.hard l⟩
  cases l with
  | single => exact Verifier.upper a
  | double => exact Regex.Emit.ordinary_upper (Verifier.upper a)

theorem combined (d : OWL.Directories)
    (a : Member .single (Certificate.capacity (OWL.interpretation d))) :
    OWL.Bounds d .single ∧ OWL.Bounds d .double :=
  ⟨OWL.complexity (ordinary_bounds a .single),OWL.complexity (ordinary_bounds a .double)⟩

end ModalDL
