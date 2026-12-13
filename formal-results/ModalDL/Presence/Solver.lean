import ModalDL.Presence.Direct
import ModalDL.Validation.Classification

/-! A verified public interface. Check the source profile before rewriting
and enumerate only source class names in the output matrix. -/
namespace ModalDL.Presence
open DL OWL Time
variable {s : Sig} {d : Directories} {a : Search}

def test (a : Search) (x : D) (o : Document s) (q : Ask s) (mode : Solver.Strategy) :=
  if Direct.Surface.Eligible o q then
    Solver.check a x (Size.taskFor (Direct.Surface.document (compile o))
      (Direct.Surface.atPoint (Direct.Surface.question (question q)))) .packed
  else Solver.check a x (Size.taskFor (compile o) (question q)) mode

def decide (a : Search) (x : D) (o : Document s) (q : Ask s) (mode : Solver.Strategy) :=
  let b := test a x o q mode
  match (question q).kind with
  | .consistency | .satisfiability => b
  | .instanceOf | .subclass => !b

def solve (a : Search) (x : D) (o : Document s) (q : Ask s)
    (mode : Solver.Strategy := .demand) : Option Bool :=
  if Validation.check o q then some (decide a x o q mode) else none

def classify (a : Search) (f : InputFile) (mode : Solver.Strategy := .demand) : Option D :=
  if Validation.test f.document f.document.roots then
    some (D.seq (fun ij => switch (decide a f.schema f.document
      (Solver.comparison ij.1 ij.2) mode)) (AllClasses.all f).asks)
  else none

def response (o : Document s) (q : Ask s) (d : Directory) : Option Bool → Prop
  | none => ¬admissible o (q.roots o)
  | some b => admissible o (q.roots o) ∧ (b=true ↔ answer o d q)

noncomputable def matrix (f : InputFile) (d : Directories) :=
  D.seq (fun z => bit (answer f.document (d f.schema) (Solver.comparison z.1 z.2)))
    (AllClasses.all f).asks

theorem dispatch (ok : Solver.Good a d) (x : D) (o : Document s) (q : Ask s)
    (h : admissible o (q.roots o)) (mode : Solver.Strategy) :
    decide a x o q mode=true ↔ (question q).answer (compile o) (d x) := by
  have g := profile h
  have result : test a x o q mode=true ↔
      (question q).kind.witness ((question q).answer (compile o) (d x)) := by
    unfold test
    split
    · rename_i eligible
      rw [Solver.check_correct ok x (Size.taskFor _ _) (Ask.profile _ _
        (Direct.Surface.point_profile (Direct.Surface.profile g))),Size.iff_answer,
        Shortcut.direct eligible]
      exact Direct.Surface.one_world _ _ _
    · exact (Solver.check_correct ok x _ (Ask.profile _ _ g) mode).trans (Size.iff_answer ..)
  unfold decide
  cases e : (question q).kind <;> simp [e,Kind.witness] at result ⊢ <;>
    first | exact result | simpa using not_congr result

theorem decide_correct (ok : Solver.Good a d) (x : D) (o : Document s) (q : Ask s)
    (h : admissible o (q.roots o)) (mode : Solver.Strategy) :
    decide a x o q mode=true ↔ answer o (d x) q :=
  (dispatch ok x o q h mode).trans (compile_correct o q (d x))

structure Correct (a : Search) (d : Directories) (signatures : Sig → Prop) : Prop where
  questions : ∀ (x : D) {s : Sig}, signatures s → ∀ (o : Document s) (q : Ask s) (mode),
    response o q (d x) (solve a x o q mode)
  hierarchy : ∀ f : InputFile, signatures f.sig → ∀ mode, classify a f mode =
    if admissible f.document f.document.roots then some (matrix f d) else none

private theorem correct (signatures : Sig → Prop)
    (h : ∀ (x : D) {s : Sig}, signatures s → ∀ (o : Document s) (q : Ask s),
      admissible o (q.roots o) → ∀ mode, decide a x o q mode=true ↔ answer o (d x) q) :
    Correct a d signatures := by
  constructor
  · intro x s hs o q mode
    unfold solve
    split
    · rename_i test
      have g := (Validation.check_iff ..).mp test
      exact ⟨g,h x hs o q g mode⟩
    · rename_i test
      exact mt (Validation.check_iff ..).mpr test
  · intro f hs mode
    simp only [classify,Validation.test_iff]
    split
    · rename_i g
      refine congrArg some (congrArg (fun k => D.seq k (AllClasses.all f).asks) (funext ?_))
      intro ij
      have yes := h f.schema hs f.document _ (Solver.comparison_safe g ij.1 ij.2) mode
      cases e : decide a f.schema f.document (Solver.comparison ij.1 ij.2) mode with
      | true => rw [bit_yes (yes.mp e)]; rfl
      | false => rw [bit_no (fun y => by rw [yes.mpr y] at e; contradiction)]; rfl
    · rfl

theorem verified (g : Transducer.member .single (Certificate.capacity (interpretation d))) :
    ∃ a : Search, Correct a d (fun _ => True) := by
  obtain ⟨a,h⟩ := Solver.exists_search (Transducer.membership.mpr g)
  exact ⟨a,correct _ (fun x _ _ => decide_correct h x)⟩

theorem verified_objects :
    ∃ a : Search, ∀ d, Correct a d (fun s => s.props=0) := by
  obtain ⟨a,h⟩ := Solver.exists_search Numeric.directory_member
  refine ⟨a,fun d => correct _ ?_⟩
  intro x s empty o q ok mode
  exact (dispatch h x o q ok mode).trans
    ((ObjectOnly.answer empty _ _ _ (d x)).trans (compile_correct o q (d x)))

end ModalDL.Presence
