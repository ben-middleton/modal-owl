import ModalDL.Direct.Decision
import ModalDL.Solver
import ModalDL.Transducer.Classes

/-! A single reference procedure for the four decoded problems. The
eligibility check is decidable. The fallback strategy is a parameter.
The returned Boolean already has the polarity of the requested answer. -/
namespace ModalDL.Solver
open DL OWL Time Direct.Surface
variable {s : Sig} {d : Directories} {a : Search}

def existence (a : Search) (x : D) (o : Document s) (q : Ask s) (fallback : Strategy) : Bool :=
  if Eligible o q then
    check a x (Size.taskFor (document o) (atPoint (question q))) .packed
  else
    check a x (Size.taskFor o q) fallback

def dispatch (a : Search) (x : D) (o : Document s) (q : Ask s) (fallback : Strategy) :=
  let b := existence a x o q fallback
  match q.kind with
  | .consistency | .satisfiability => b
  | .instanceOf | .subclass => !b

theorem existence_correct (ok : Good a d) (x : D) (o : Document s) (q : Ask s)
    (h : admissible o (q.roots o)) (fallback : Strategy) :
    existence a x o q fallback=true ↔ Access.test o (d x) q := by
  unfold existence
  split
  · rename_i g
    rw [check_correct ok x (Size.taskFor _ _) ((atPoint (question q)).profile _ (point_profile (profile h))),
      Size.iff_answer,accessible g]
    exact one_world o q (d x)
  · rw [check_correct ok x (Size.taskFor o q) (q.profile o h),Size.iff_answer,Access.iff_witness]

theorem dispatch_correct (ok : Good a d) (x : D) (o : Document s) (q : Ask s)
    (h : admissible o (q.roots o)) (fallback : Strategy) :
    dispatch a x o q fallback=true ↔ q.answer o (d x) := by
  have z := (existence_correct ok x o q h fallback).trans (Access.iff_witness ..)
  unfold dispatch
  cases e : q.kind <;> simp [e,Kind.witness] at z ⊢ <;>
    first | exact z | simpa using not_congr z

theorem dispatch_decides (g : Transducer.member .single (Certificate.capacity (interpretation d))) :
    ∃ a : Search, ∀ (x : D) {s : Sig} (o : Document s) (q : Ask s),
      admissible o (q.roots o) → ∀ fallback,
        dispatch a x o q fallback=true ↔ q.answer o (d x) := by
  obtain ⟨a,h⟩ := exists_search (Transducer.membership.mpr g)
  exact ⟨a,fun x _ o q h' => dispatch_correct h x o q h'⟩

theorem dispatch_objects :
    ∃ a : Search, ∀ {s : Sig}, s.props=0 → ∀ (o : Document s) (q : Ask s),
      admissible o (q.roots o) → ∀ fallback d, dispatch a (.num 0) o q fallback=true ↔ q.answer o d := by
  obtain ⟨a,g⟩ := dispatch_decides (Transducer.membership.mp Numeric.directory_member)
  exact ⟨a,fun {_} e o q h m d => (g _ o q h m).trans (ObjectOnly.answer e o q _ d)⟩

end ModalDL.Solver
