import ModalEL.FP.Postprocess
import ModalEL.FP.Positive

/-! Appendix B. FP-completeness under logspace metric reductions.
The direct machine reduction works on every profile containing the
role-free conjunction fragment. For the full syntax the only complexity
premise is the polynomial-time single-pair upper bound of Theorem 2. -/

namespace ModalEL.FP.Full
open Simulation

/-- Reduce every deterministic polynomial-time word function to a single
classification. The two fixed streams have logarithmic work bounds. -/
theorem hard (p : Profile) : Hard (presentation p).problem := by
  rintro f ⟨m, q, hq, computes⟩
  obtain ⟨e, clock⟩ := Log.polynomial hq
  refine ⟨pre m e, Emit.post e, small _, small _, fun x => ?_⟩
  refine ⟨ofHorn (task m x (q x.length)), legal p (Simulation.legal ..),
    preprocessing m p (clock x.length), ?_⟩
  exact (Emit.postprocessing m (clock x.length [])).trans (computes x).2

theorem complete (p : Profile) (pairs : Member (presentation p).pairs) :
    Complete (presentation p).problem :=
  ⟨Presentation.upper_from_pairs pairs, hard p⟩

/-- For every such profile, polynomial-time atomic subsumption is
necessary and sufficient for FP-completeness of classification. -/
theorem complete_iff (p : Profile) :
    Complete (presentation p).problem ↔ Member (presentation p).pairs :=
  ⟨fun h => Presentation.pair_of_upper h.1, complete p⟩

/-- Link the transfer theorem to the public, oracle-based algorithm.
Here the procedure need only implement the existing checker in polynomial
time. Correctness of all its single-pair answers follows from the verified
modal reduction and correctness on the ordinary queries. -/
theorem from_checker (p : Profile) (oracle : ∀ d : Document, Presence.Oracle d.batch.v)
    (ok : ∀ d : Document, (presentation p).legal d → ∀ i ∈ d.ids, ∀ j ∈ d.ids,
      Presence.valid d.axioms d.batch.d (oracle d) i j)
    (a : ModalDL.Time.Prog)
    (runs : ∀ d : Document, (presentation p).legal d → ∀ i ∈ d.ids, ∀ j ∈ d.ids,
      a.run (.pair ((presentation p).code d) (.pair (.num i) (.num j))) =
        ModalDL.Time.switch (Presence.checkPair d.axioms (oracle d) i j).1) :
    Complete (presentation p).problem := by
  refine ⟨Presentation.upper (a := a) ?_, hard p⟩
  intro (d : Document) hd i hi j hj
  have entry := d.batch.hierarchy_entry rfl (oracle d) (ok d hd) hi hj
  have atPair : (i,j) ∈ cross d.batch.ids d.batch.ids Prod.mk := mem_cross.mpr ⟨i,hi,j,hj,rfl⟩
  rw [Presence.hierarchy, List.mem_filter, and_iff_right atPair] at entry
  change (Presence.checkPair d.axioms (oracle d) i j).1 = true ↔ d.batch.entails i j at entry
  change _ = ModalDL.Time.bit (d.batch.entails i j)
  rw [runs d hd i hi j hj, ← entry]
  cases (Presence.checkPair d.axioms (oracle d) i j).1 <;>
    simp [ModalDL.Time.bit, ModalDL.Time.switch]

/-- Both bounds on the same OWL input representation, without any
oracle, decision procedure, or prior complexity result as a hypothesis. -/
theorem positive_complete : Complete (presentation positive).problem :=
  complete positive positive_pairs

end ModalEL.FP.Full
