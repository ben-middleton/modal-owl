import ModalDL.Short.Presentation

namespace ModalDL.Short
open Time Lowering Decision FunctionProblem OWL DL

variable {P : Family} {d e : Directories} {b : Bool}

theorem included (p : Presentation P) {z : Lower.Batch} (g : permitted .single z) (fs) :
    P z.sig (Objects.document z fs) := by
  apply p.contains _ _ rfl
  rw [Objects.role_eq]
  exact z.no_chains (g.2 rfl)

theorem unrestricted {z : Lower.Batch} (g : permitted .single z) : permitted .double z :=
  ⟨g.1,fun h => nomatch h⟩

theorem lower (p : Presentation P) (k : Kind) (skip : b=true → k≠.consistency) :
    (hardInputs .single).Reduces (witness P d b k) := by
  refine ⟨Objects.emit .double k,?_⟩
  intro a g
  have h := one_legal .single g
  have w := unrestricted h
  exact ⟨Objects.problem (oneInput a) .double (0 : Fin 1) k,
    ⟨Objects.legal _ _ _ w k,included p h _,fun t => Objects.consistent _ _ _ _ w (skip t)⟩,
    Objects.emit_eval .double a k,Objects.correct (oneInput a) .double d (0 : Fin 1) w k⟩

theorem hierarchy_lower (p : Presentation P) :
    (batchAnswers .single).Metric (hierarchy P d b) := by
  refine ⟨Objects.buildHierarchy .double,extract,?_⟩
  intro z h
  have u := unrestricted h
  have g := Objects.vocabulary_legal z .double d u
  exact ⟨Objects.vocabulary z .double,⟨g.1,included p h _,fun _ => g.2⟩,
    Objects.build_eval z .double,Objects.extract_correct z .double d u⟩

structure Bounds (P : Family) (d : Directories) : Prop where
  consistency : Complete .single (decision P d false .consistency)
  satisfiability : ∀ b, Complete .single (decision P d b .satisfiability)
  instanceOf : ∀ b, CoComplete .single (decision P d b .instanceOf)
  subclass : ∀ b, CoComplete .single (decision P d b .subclass)
  hierarchy : ∀ b, ParallelComplete .single (hierarchy P d b)

theorem complexity (p : Presentation P) (g : Compatible P d e)
    (u : Member .single (Certificate.capacity (interpretation e))) : Bounds P d := by
  have z := ordinary_bounds u .single
  have h (b : Bool) (k : Kind) (skip : b=true → k≠.consistency) :
      Complete .single (witness P d b k) :=
    ⟨z.upper.pull ((reduce p g k).trans (OWL.upper ..)),z.lower.push (lower p k skip)⟩
  exact {
    consistency := h false .consistency (by simp)
    satisfiability := fun b => h b .satisfiability (by simp)
    instanceOf := fun b => co_iff.mpr (h b .instanceOf (by simp))
    subclass := fun b => co_iff.mpr (h b .subclass (by simp))
    hierarchy := fun _ => ⟨(OWL.complexity z).hierarchy.1.pull (groups p g),
      (batch_hard z.lower).push (hierarchy_lower p)⟩
  }

theorem polynomial (p : Presentation P)
    (u : Member .single (Certificate.capacity (interpretation d))) : Bounds P d :=
  complexity p (Compatible.self P d) u

theorem object_only (p : Presentation P) (d : Directories) : Bounds (objects P) d :=
  complexity p.objects (Compatible.objects P d Numeric.directory) Numeric.directory_member

theorem chainless_bounds (u : Member .single (Certificate.capacity (interpretation d))) :
    Bounds chainless d := polynomial presentation u

theorem chainless_objects (d : Directories) :
    Bounds (objects chainless) d := object_only presentation d

end ModalDL.Short
