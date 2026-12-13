import ModalDL.Data.Request
import ModalDL.Results

/-! The hypothesis in the combined results is necessary as well
as sufficient for the single-exponential bound. The converse uses
only consistency of instances with no roles or modal operators. -/
namespace ModalDL.Results
open OWL Time Transducer
variable (d : Directories)

theorem capacity_iff :
    member .single (Certificate.capacity (interpretation d)) ↔
    member .single (OWL.decision d .single .consistency) := by
  constructor
  · exact fun g => (combined d g .single).1.consistency.1
  · exact fun g => membership.mp ((membership.mpr g).pull (DataTest.reduction d .single))

theorem chainless_iff :
    member .single (Certificate.capacity (interpretation d)) ↔
    member .single (Short.decision Short.chainless d false .consistency) := by
  constructor
  · exact fun g => (polynomial_roles d Short.presentation g).1.consistency.1
  · exact fun g => membership.mp ((membership.mpr g).pull (DataTest.chainless d))

theorem both_levels_iff :
    member .single (Certificate.capacity (interpretation d)) ↔
    ∀ l, Table l (OWL.decision d l) (AllClasses.full d (AllClasses.profile l)) ∧
      Promised l (promised d l) (AllClasses.full d (fun f => AllClasses.profile l f ∧ f.consistent d)) :=
  ⟨combined d,fun h => (capacity_iff d).mpr (h .single).1.consistency.1⟩

end ModalDL.Results
