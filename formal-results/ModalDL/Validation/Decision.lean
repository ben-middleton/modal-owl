import ModalDL.Validation.Profile
import ModalDL.Dispatch

/-! A total interface on decoded, typed inputs. None reports failure of
the profile conditions. A returned Boolean answers the actual question,
including reversal for the two entailment problems. -/
namespace ModalDL.Solver
open DL OWL Time
variable {s : Sig} {d : Directories} {a : Search}

def solve (a : Search) (x : D) (o : Document s) (q : Ask s)
    (fallback : Strategy := .demand) : Option Bool :=
  if Validation.check o q then some (dispatch a x o q fallback) else none

def response (o : Document s) (q : Ask s) (d : Directory) : Option Bool → Prop
  | none => ¬admissible o (q.roots o)
  | some b => admissible o (q.roots o) ∧ (b=true ↔ q.answer o d)

theorem rejection (a : Search) (x : D) (o : Document s) (q : Ask s) (mode) :
    solve a x o q mode=none ↔ ¬admissible o (q.roots o) := by
  simp [solve,Validation.check_iff]

theorem solve_correct (ok : Good a d) (x : D) (o : Document s) (q : Ask s) (mode) :
    response o q (d x) (solve a x o q mode) := by
  unfold solve
  split
  · rename_i h
    have g := (Validation.check_iff ..).mp h
    exact ⟨g,dispatch_correct ok x o q g mode⟩
  · rename_i h
    exact mt (Validation.check_iff ..).mpr h

theorem all_queries (g : Transducer.member .single (Certificate.capacity (interpretation d))) :
    ∃ a : Search, ∀ (x : D) {s : Sig} (o : Document s) (q : Ask s) (mode),
      response o q (d x) (solve a x o q mode) := by
  obtain ⟨a,h⟩ := exists_search (Transducer.membership.mpr g)
  exact ⟨a,fun x _ o q mode => solve_correct h x o q mode⟩

theorem all_objects :
    ∃ a : Search, ∀ {s : Sig}, s.props=0 → ∀ (o : Document s) (q : Ask s) (mode d),
      response o q d (solve a (.num 0) o q mode) := by
  obtain ⟨a,h⟩ := all_queries (Transducer.membership.mp Numeric.directory_member)
  refine ⟨a,?_⟩
  intro s u o q mode d
  have k := h (.num 0) o q mode
  cases e : solve a (.num 0) o q mode <;> rw [e] at k
  · exact k
  · exact ⟨k.1,k.2.trans (ObjectOnly.answer u o q _ _)⟩

end ModalDL.Solver
