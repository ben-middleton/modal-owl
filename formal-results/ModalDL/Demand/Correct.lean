import ModalDL.Demand.Terms
import ModalDL.OWL.Oracle

namespace ModalDL.Demand.Terms
open DL Query
variable {s : Sig} {m : Nat}

theorem query_iff (t : Flat s m) (d : DataMap) (v : View s m)
    (pool used : Types m) (q : Need s.names m) (z : Mode m) :
    Ordinary (query t v pool used q z) d ↔ feasible (t.problem d) v pool used q z := by
  constructor
  · rintro ⟨l,h,a,b⟩
    let w : t.State d := ⟨l,h.roles,h.datas,fun _ e => h.sub _ (List.mem_append_left _ e),h.keys⟩
    have both := (guards_iff t v pool w).mp (fun _ e =>
      h.sub _ (List.mem_append_right _ (List.mem_append_left _ e)))
    exact ⟨w,both.1,(obligation_iff t v w q).mp a,both.2,
      (extra_iff t v used w z).mp ⟨fun _ e =>
        h.sub _ (List.mem_append_right _ (List.mem_append_right _ e)),b⟩⟩
  · rintro ⟨l,h,a,b,c⟩
    obtain ⟨g,k⟩ := (extra_iff t v used l z).mpr c
    refine ⟨l.val,⟨l.property.roles,l.property.datas,?_,l.property.keys⟩,
      (obligation_iff t v l q).mpr a,k⟩
    intro u hu
    rcases List.mem_append.mp hu with e|e
    · exact l.property.sub u e
    rcases List.mem_append.mp e with f|f
    · exact (guards_iff t v pool l).mpr ⟨h,b⟩ u f
    · exact g u f

def run (t : Flat s m) (backend : Task s (Plain s m) → Bool) : Check s.names m :=
  fun v pool used q z => backend (query t v pool used q z)

theorem run_correct (t : Flat s m) (d : DataMap)
    (backend : Task s (Plain s m) → Bool)
    (ok : ∀ v pool used q z, backend (query t v pool used q z)=true ↔
      Ordinary (query t v pool used q z) d) :
    Correct (t.problem d) (run t backend) :=
  fun v pool used q z => (ok ..).trans (query_iff t d v pool used q z)

open OWL

def compileQuestion (o : Document s) (q : Ask s) := compile (Size.taskFor o q)

/-- The Boolean searches for a model on the first two questions
and for a countermodel on the other two. -/
theorem answer (o : Document s) (a : Ask s) (d : Directory)
    (backend : Task s (Plain s (DL.table (Size.taskFor o a)).length) → Bool)
    (ok : ∀ v pool used q z, backend (query (compileQuestion o a) v pool used q z)=true ↔
      Ordinary (query (compileQuestion o a) v pool used q z) d.map) :
    Demand.search (run (compileQuestion o a) backend)=true ↔ a.kind.witness (a.answer o d) :=
  (Demand.correct (run_correct _ _ _ ok)).trans
    ((compile_correct (Size.taskFor o a) d.map).symm.trans (Size.iff_answer o a d))

end ModalDL.Demand.Terms
