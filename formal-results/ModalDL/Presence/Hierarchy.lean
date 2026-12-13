import ModalDL.Presence.Reductions

/-! The public classification problem lists just the class names in
the input. Form the square before adding any private vocabulary. -/
namespace ModalDL.Presence.Reduction
open Time Time.Prog DL OWL Decision FunctionProblem
variable {s : Sig} {P Q : Short.Family} {d : Directories} {b : Bool} {l t : Level}

def pairQuery (f : InputFile) (z : Nat × Nat) : OWL.Problem :=
  ⟨f,Solver.comparison z.1 z.2⟩

theorem query_list (f : InputFile) (h : f.supplied l) :
    (after Classify.allPairs (AllClasses.augment l)).run (AllClasses.input f) =
      D.seq (fun z => (pairQuery f z).code) (AllClasses.all f).asks := by
  rw [run_after,AllClasses.augment_eval h]
  exact bind_to (a:=D.num) rfl (fun _ _ => map_to (a:=D.num) rfl (fun _ _ => rfl))

theorem parallel (g : Member t (witness P d l b .subclass)) :
    Parallel t (hierarchy P d l b) := by
  obtain ⟨L,u,z⟩ := g.totalize
  refine ⟨L,after Classify.allPairs (AllClasses.augment l),Classify.invert,u,?_⟩
  intro f h
  obtain ⟨⟨a,w⟩,v,c⟩ := h
  change Classify.invert.run (.pair (AllClasses.input f) (replies L
    ((after Classify.allPairs (AllClasses.augment l)).run (AllClasses.input f)))) = matrix f d
  rw [query_list f w,replies,D.list_seq,D.seq_map]
  refine map_eval _ _ _ (fun p => bit (L (pairQuery f p).code)) (AllClasses.all f).asks _ rfl ?_
  intro p _
  exact flip_bit (z (pairQuery f p) ⟨⟨rfl,Solver.comparison_safe a _ _,w⟩,v,c⟩)

theorem names (o : Document s) : AllClasses.names (persist o) = AllClasses.names o := by
  have empty : (people s).flatMap (fun _ => ([] : List Nat)) = [] := by simp [List.flatMap_eq_nil_iff]
  simp [empty,AllClasses.names,AllClasses.head,AllClasses.atom,persist,requireHere,Document.roots,
    Law.roots,OWL.pool,Concept.parts,List.flatMap_append,List.flatMap_map,
    List.flatMap_assoc,Function.comp_def]

theorem output (f : InputFile) :
    matrix (totalFile f) d = (AllClasses.all f).matrix d := by
  unfold matrix Vocabulary.matrix
  simp only [Vocabulary.asks,AllClasses.all,totalFile,names]
  exact congrArg (fun a => D.seq a (AllClasses.all f).asks)
    (funext fun z => congrArg bit (propext (persist_correct _ _ _)))

def baseProfile (Q : Short.Family) (d : Directories) (l : Level) (b : Bool) (f : InputFile) :=
  AllClasses.profile l f ∧ Q f.sig f.document ∧ (b=true → f.consistent d)

theorem hierarchy_lower (contains : ∀ s (o : Document s), Q s o → P s (persist o)) :
    (AllClasses.full d (baseProfile Q d l b)).Metric (hierarchy P d l b) := by
  refine ⟨both copy.left (replace l Program.persistent copy.right),copy.right,?_⟩
  intro f h
  obtain ⟨⟨a,w⟩,v,c⟩ := h
  refine ⟨totalFile f,⟨⟨?_,total_supplied w⟩,contains _ _ v,fun e => total_consistent (c e)⟩,
    Compiler.pair_congr rfl (run w rfl (Program.persistent_eval _)),output f⟩
  simpa only [AllClasses.all,totalFile,Ask.roots,Ask.operands,List.append_nil] using
    (persist_profile (o:=f.document) (q:=.consistency) (by
      simpa only [AllClasses.all,Ask.roots,Ask.operands,List.append_nil] using a))

end ModalDL.Presence.Reduction
