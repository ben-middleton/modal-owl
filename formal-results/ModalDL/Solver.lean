import ModalDL.Demand.Export
import ModalDL.OWL.Algorithm

/-! Three deterministic search strategies over decoded OWL. A single
ordinary certificate search suffices for all three. The proof uses no
assumption on the answers of an external DL implementation. -/
namespace ModalDL.Solver
open DL OWL Time Roles
variable {s : Sig} {m : Nat} {d : Directories} {a : Search}

inductive Strategy | packed | deletion | demand

def packed (a : Search) (x : D) (t : Input s) :=
  a.run (.pair x (Enc.theory (Target.reduce t)))

def localCall (a : Search) (x : D) (u : Task s (Plain s m)) :=
  packed a x (Export.encode u)

def check (a : Search) (x : D) (t : Input s) : Strategy → Bool
  | .packed => packed a x t
  | .deletion => (Elimination.run (Query.oracle (compile t) (localCall a x))).any Prod.fst
  | .demand => Demand.search (Demand.Terms.run (compile t) (localCall a x))

def answer (a : Search) (x : D) (o : Document s) (q : Ask s) (mode : Strategy) :=
  let b := check a x (Size.taskFor o q) mode
  match q.kind with
  | .consistency | .satisfiability => b
  | .instanceOf | .subclass => !b

def Good (a : Search) (d : Directories) :=
  Solves (ordinary (interpretation d) .double) a.run

theorem packed_correct (ok : Good a d) (x : D) (t : Input s) (h : Profile t) :
    packed a x t=true ↔ Holds t (d x).map := by
  let u : OrdinaryInput := ⟨x,s,_,Target.reduce t,none⟩
  exact (ok u ⟨reduce_profile h,trivial⟩).trans (Target.reduce_correct ..).symm

theorem local_correct (ok : Good a d) (x : D) (u : Task s (Plain s m)) (h : Profile u) :
    localCall a x u=true ↔ Ordinary u (d x).map :=
  (packed_correct ok x _ (Export.profile h)).trans (Export.encode_iff u _)

theorem check_correct (ok : Good a d) (x : D) (t : Input s) (h : Profile t) (mode : Strategy) :
    check a x t mode=true ↔ Holds t (d x).map := by
  obtain ⟨S,k⟩ := h
  cases mode with
  | packed => exact packed_correct ok x t ⟨S,k⟩
  | deletion =>
    exact Query.decide t _ _ (fun g q =>
      local_correct ok x _ (LocalProfile.standard (compile_valid k) g q))
  | demand =>
    have b := Demand.Terms.run_correct (compile t) (d x).map (localCall a x)
      (fun _ _ _ _ _ => local_correct ok x _ (Demand.Terms.profile (compile_valid k) ..))
    exact (Demand.correct b).trans (compile_correct ..).symm

theorem answer_correct (ok : Good a d) (x : D) (o : Document s) (q : Ask s)
    (h : admissible o (q.roots o)) (mode : Strategy) :
    answer a x o q mode=true ↔ q.answer o (d x) := by
  have g := (check_correct ok x (Size.taskFor o q) (q.profile o h) mode).trans
    (Size.iff_answer o q (d x))
  unfold answer
  cases e : q.kind <;> simp [e,Kind.witness] at g ⊢ <;>
    first | exact g | simpa using not_congr g

theorem exists_search (g : Decision.Member .single (Certificate.capacity (interpretation d))) :
    ∃ a, Good a d := by
  obtain ⟨a,_,e⟩ := (ordinary_bounds g .double).upper.search
  exact ⟨a,e⟩

theorem decide (g : Decision.Member .single (Certificate.capacity (interpretation d))) :
    ∃ a : Search, ∀ (x : D) {s : Sig} (o : Document s) (q : Ask s),
      admissible o (q.roots o) → ∀ mode, answer a x o q mode=true ↔ q.answer o (d x) := by
  obtain ⟨a,h⟩ := exists_search g
  exact ⟨a,fun x _ o q g => answer_correct h x o q g⟩

theorem objects :
    ∃ a : Search, ∀ {s : Sig}, s.props=0 → ∀ (o : Document s) (q : Ask s),
      admissible o (q.roots o) → ∀ mode d, answer a (.num 0) o q mode=true ↔ q.answer o d := by
  obtain ⟨a,g⟩ := decide Numeric.directory_member
  refine ⟨a,?_⟩
  intro s e o q h mode d
  exact (g _ o q h mode).trans (ObjectOnly.answer e o q _ d)

end ModalDL.Solver
