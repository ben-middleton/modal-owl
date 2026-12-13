import ModalDL.OWL.Guards

namespace ModalDL.OWL
open DL Time Time.Prog Time.Compiler Time.Lowering Decision FunctionProblem

namespace Objects
variable (b : Lower.Batch) (l : Level) (d : Directories)

def vocabulary : Vocabulary := ⟨file b l [],b.names⟩

theorem vocabulary_legal (h : permitted l b) :
    (consistentHierarchy d l).legal (vocabulary b l) := by
  have g := doc_profile b [] h.1 [] (by simp)
  rw [List.append_nil] at g
  exact ⟨⟨g,supplied b l h _⟩,file_consistent b l d h⟩

def buildHierarchy (l : Level) :=
  both (both (num 0) (augment l (render combine (num 0)))) Lowering.pairs

theorem build_eval : (buildHierarchy l).run (Enc.batch b) = (vocabulary b l).code :=
  pair_congr (pair_congr rfl (file_code b l (fs:=[]) rfl)) (pairs_eval b)

theorem matrix_eq :
    (vocabulary b l).matrix d = (classify b l).matrix (interpretation d) := by
  change D.seq (fun z : Nat × Nat => bit ((vocabulary b l).entails d z.1 z.2))
    (classify b l).pairs = _
  refine congrArg (fun f => D.seq f (classify b l).pairs) (funext fun z => congrArg bit
    (propext ?_))
  exact forall_congr' fun f => imp_congr (plain_model b d f) Iff.rfl

theorem extract_correct (h : permitted l b) :
    extract.run (.pair (Enc.batch b) ((vocabulary b l).matrix d)) = results b := by
  rw [matrix_eq]
  exact extract_eval b l _ h

end Objects

theorem lower (d : Directories) (l k) :
    (hardInputs l).Reduces (witness d l k) := by
  refine ⟨Objects.emit l k,?_⟩
  intro a g
  have h := one_legal l g
  exact ⟨Objects.problem (oneInput a) l (0 : Fin 1) k,
    Objects.legal _ _ _ h k,Objects.emit_eval l a k,Objects.correct (oneInput a) l d (0 : Fin 1) h k⟩

theorem lower_consistent (d : Directories) (l k) (e : k ≠ .consistency) :
    (hardInputs l).Reduces (promisedWitness d l k) := by
  refine ⟨Objects.emit l k,?_⟩
  intro a g
  have h := one_legal l g
  exact ⟨Objects.problem (oneInput a) l (0 : Fin 1) k,
    ⟨Objects.legal _ _ _ h k,Objects.consistent _ _ _ _ h e⟩,
    Objects.emit_eval l a k,Objects.correct (oneInput a) l d (0 : Fin 1) h k⟩

theorem hierarchy_lower (d l) :
    (batchAnswers l).Metric (hierarchy d l) ∧
    (batchAnswers l).Metric (consistentHierarchy d l) := by
  constructor
  · refine ⟨Objects.buildHierarchy l,extract,?_⟩
    intro b h
    exact ⟨Objects.vocabulary b l,(Objects.vocabulary_legal b l d h).1,
      Objects.build_eval b l,Objects.extract_correct b l d h⟩
  · refine ⟨Objects.buildHierarchy l,extract,?_⟩
    intro b h
    exact ⟨Objects.vocabulary b l,Objects.vocabulary_legal b l d h,
      Objects.build_eval b l,Objects.extract_correct b l d h⟩

end ModalDL.OWL
