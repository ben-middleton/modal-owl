import ModalDL.OWL.Upper

namespace ModalDL.OWL
open DL Time Roles Decision FunctionProblem Prog

structure Vocabulary extends InputFile where
  names : List Nat

namespace Vocabulary
variable (h : Vocabulary) (d : Directories)
def code := D.pair (.pair h.schema h.toInputFile.code) (D.seq D.num h.names)
def legal (l : Level) := admissible h.document h.document.roots ∧ h.supplied l

def asks := h.names.flatMap (fun i => h.names.map (Prod.mk i))
def entails (i j) := Ask.answer h.document (d h.schema) (.subclass (.atom i) (.atom j))
noncomputable def matrix := D.seq (fun z => bit (h.entails d z.1 z.2)) h.asks

def compile : Classify :=
  ⟨h.schema,h.sig,h.document.normalize (pool h.document.roots),h.bank,h.names.map original⟩

theorem run {l} (g : h.legal l) : (Builder.matrix l).run h.code = h.compile.code := by
  let doc := Builder.readDoc l copy.left.right
  have a : doc.run h.code = Code.document h.document := h.read_correct g.2 rfl
  rw [Builder.matrix,run_both,run_both]
  refine Compiler.pair_congr (Compiler.pair_congr rfl (h.retain_correct g.2 ?_ rfl)) ?_
  · rw [run_after,run_both,Builder.makePool_eval (Builder.roots_eval _ a),a,Builder.normalize_eval]
    rfl
  · exact map_to (a:=D.num) rfl (fun _ _ => rfl)

theorem profile {l} (g : h.legal l) : h.compile.legal l := ⟨Document.profile g.1,g.2⟩

theorem named_pairs : h.compile.pairs =
    h.asks.map (fun z => (original z.1,original z.2)) := by
  simp only [Classify.pairs,compile,asks,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]

theorem matrix_correct : h.compile.matrix (interpretation d) = h.matrix d := by
  rw [Classify.matrix,named_pairs,D.seq_map]
  exact congrArg (fun f => D.seq f h.asks) (funext fun z => congrArg bit (propext
    (h.document.subclass (d h.schema) z.1 z.2)))

theorem consistent_iff :
    h.compile.ontology.consistent (interpretation d h.schema) ↔ h.consistent d :=
  h.document.normalize_correct (d h.schema) (fun _ => id)

end Vocabulary

noncomputable def hierarchy (d : Directories) (l : Level) : FunctionProblem :=
  ⟨Vocabulary,Vocabulary.code,fun h => h.legal l,fun h => h.matrix d⟩

noncomputable def consistentHierarchy (d : Directories) (l : Level) : FunctionProblem :=
  {hierarchy d l with legal := fun h => h.legal l ∧ h.consistent d}

theorem hierarchy_upper (d l) :
    (hierarchy d l).Metric (Time.hierarchy (interpretation d) l) ∧
    (consistentHierarchy d l).Metric (Time.consistentHierarchy (interpretation d) l) := by
  constructor
  · refine ⟨Builder.matrix l,copy.right,?_⟩
    intro h g
    exact ⟨h.compile,h.profile g,h.run g,h.matrix_correct d⟩
  · refine ⟨Builder.matrix l,copy.right,?_⟩
    intro h g
    exact ⟨h.compile,⟨h.profile g.1,(h.consistent_iff d).mpr g.2⟩,h.run g.1,h.matrix_correct d⟩

end ModalDL.OWL
