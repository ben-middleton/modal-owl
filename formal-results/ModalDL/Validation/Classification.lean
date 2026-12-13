import ModalDL.Validation.Decision
import ModalDL.OWL.FullHierarchy

/-! A single ordinary search for all five tasks. Reject an inadmissible
hierarchy before enumerating pairs, even if the vocabulary is empty.
A named subclass query cannot introduce a new simplicity obligation.
This algorithm computes its own automata and ignores any supplied bank. -/
namespace ModalDL.Solver
open DL OWL Time
variable {s : Sig} {d : Directories} {a : Search}

def comparison (i j : Nat) : Ask s := .subclass (.atom i) (.atom j)

theorem comparison_safe {o : Document s} (h : admissible o o.roots) (i j : Nat) :
    admissible o ((comparison i j).roots o) := by
  obtain ⟨S,k⟩ := h
  refine ⟨S,k.toBase,k.roles,?_⟩
  simp only [comparison,Ask.roots,Ask.operands,OWL.pool,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,Concept.parts,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨k.terms,⟨trivial,by simp⟩,⟨trivial,by simp⟩,by simp⟩

def classify (a : Search) (f : InputFile) (mode : Strategy := .demand) : Option D :=
  if Validation.test f.document f.document.roots then
    some (D.seq (fun ij => switch (dispatch a f.schema f.document
      (comparison ij.1 ij.2) mode)) (AllClasses.all f).asks)
  else none

theorem rejected_file (a : Search) (f : InputFile) (mode) :
    classify a f mode=none ↔ ¬admissible f.document f.document.roots := by
  simp [classify,Validation.test_iff]

theorem classify_correct (ok : Good a d) (f : InputFile) (mode) :
    classify a f mode =
      if admissible f.document f.document.roots then some ((AllClasses.all f).matrix d)
      else none := by
  simp only [classify,Validation.test_iff]
  split
  · rename_i h
    refine congrArg some (congrArg (fun k => D.seq k (AllClasses.all f).asks) (funext ?_))
    intro ij
    have g := dispatch_correct ok f.schema f.document _ (comparison_safe h ij.1 ij.2) mode
    change switch (dispatch _ _ _ _ _) =
      bit ((comparison ij.1 ij.2).answer f.document (d f.schema))
    cases e : dispatch a f.schema f.document (comparison ij.1 ij.2) mode with
    | true => rw [bit_yes (g.mp e)]; rfl
    | false => rw [bit_no (fun y => by rw [g.mpr y] at e; contradiction)]; rfl
  · rfl

/-- A single choice of search bounds and verifier suffices for both
point queries and the full matrix, with any of the three fallbacks. -/
structure Correct (a : Search) (d : Directories) (signatures : Sig → Prop) : Prop where
  questions : ∀ (x : D) {s : Sig}, signatures s → ∀ (o : Document s) (q : Ask s) (mode),
    response o q (d x) (solve a x o q mode)
  hierarchy : ∀ f : InputFile, signatures f.sig → ∀ mode, classify a f mode =
    if admissible f.document f.document.roots then some ((AllClasses.all f).matrix d)
    else none

theorem verified (g : Transducer.member .single (Certificate.capacity (interpretation d))) :
    ∃ a : Search, Correct a d (fun _ => True) := by
  obtain ⟨a,ok⟩ := exists_search (Transducer.membership.mpr g)
  exact ⟨a,fun x _ _ => solve_correct ok x,fun f _ => classify_correct ok f⟩

theorem verified_objects :
    ∃ a : Search, ∀ d, Correct a d (fun s => s.props=0) := by
  obtain ⟨a,ok⟩ := verified (Transducer.membership.mp Numeric.directory_member)
  refine ⟨a,fun d => ⟨?_,?_⟩⟩
  · intro x s z o q mode
    have h := ok.questions x trivial o q mode
    cases e : solve a x o q mode <;> rw [e] at h
    · exact h
    · exact ⟨h.1,h.2.trans (ObjectOnly.answer z o q _ _)⟩
  · intro f h mode
    rw [ok.hierarchy f trivial mode,ObjectOnly.matrix (AllClasses.all f) h Numeric.directory d]

end ModalDL.Solver
