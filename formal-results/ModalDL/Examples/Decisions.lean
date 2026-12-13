import ModalDL.Dispatch
import ModalDL.Examples.Return
import ModalDL.Examples.Successors
import ModalDL.Examples.Nominal

/-! Test both branches on the decoded examples. These proofs use the
specification of the finite search to establish its Boolean answers.
The proof avoids running the exhaustive certificate enumeration. -/
namespace ModalDL.Examples
open DL OWL Roles Solver Time Direct.Surface
variable {u : Sig} {a₀ : Search} {d : Directories}

def ordinaryRole (r : Role u) := r ≠ .top ∧ r ≠ .bot

theorem noRoles : Base [] (@ordinaryRole u) := by
  apply base_of_respects (p:=fun _ => 0)
  · exact fun _ => rfl
  · intro r
    cases r <;> simp [ordinaryRole,Role.inv]
  · exact fun g => g.1 rfl
  · exact fun g => g.2 rfl
  · simp
  · simp [source]

namespace Return

def back : Ask s := .subclass child (.possible (.both adult (.possible child)))

theorem direct_path : Eligible actual back := by decide

theorem allowed : admissible actual (back.roots actual) := by
  refine ⟨ordinaryRole,noRoles,?_,?_⟩
  · simp [actual,Law.simple]
  · simp [back,Ask.roots,Ask.operands,Document.roots,actual,Fact.roots,Law.roots,OWL.pool,
      Concept.parts,Concept.safeAt,child,adult]

theorem result (ok : Good a₀ d) (x : D) (m) :
    dispatch a₀ x actual back m = true :=
  (dispatch_correct ok x actual back allowed m).mpr (can_return (d x))

end Return

namespace Successors
def nested : Ask s := .instanceOf a (two (.necessary (.possible E)))
def unnamed : Ask s := .instanceOf a (two (.both other (.necessary (.possible E))))
def current : Ask s := .instanceOf a (two E)

theorem paths : Eligible exampleDoc nested ∧ ¬Eligible exampleDoc unnamed ∧
    Eligible exampleDoc current := by decide

theorem allowed (q : Ask s) (e : q=nested ∨ q=unnamed ∨ q=current ∨ q=.satisfiability C) :
    admissible exampleDoc (q.roots exampleDoc) := by
  refine ⟨ordinaryRole,noRoles,?_,?_⟩
  · simp [exampleDoc,Law.simple]
  · rcases e with rfl|rfl|rfl|rfl <;>
      simp [nested,unnamed,current,Ask.roots,Ask.operands,Document.roots,exampleDoc,
        Fact.roots,Law.roots,OWL.pool,Concept.parts,Concept.safeAt,two,other,A,E,C,Z,r,ordinaryRole]

theorem no_C (d : Directory) : ¬Ask.answer exampleDoc d (.satisfiability C) := by
  rintro ⟨f,h,x,hx⟩
  exact (vectors h f.point x).2
    (h.1 f.point (.sub C (.possible Z)) (by simp [exampleDoc]) x hx)

theorem results (ok : Good a₀ d) (x : D) (m) :
    dispatch a₀ x exampleDoc nested m = true ∧
    dispatch a₀ x exampleDoc unnamed m = true ∧
    dispatch a₀ x exampleDoc current m = false ∧
    dispatch a₀ x exampleDoc (.satisfiability C) m = false := by
  have z (q) (e) := dispatch_correct ok x exampleDoc q (allowed q e) m
  exact ⟨(z _ (.inl rfl)).mpr (two_necessary _),
    (z _ (.inr (.inl rfl))).mpr (two_others _),
    Bool.eq_false_iff.mpr fun h => unforced _ ((z _ (.inr (.inr (.inl rfl)))).mp h),
    Bool.eq_false_iff.mpr fun h => no_C _ ((z _ (.inr (.inr (.inr rfl)))).mp h)⟩

end Successors

namespace Nominal

def impossibleDoc : Document s :=
  ⟨[.different [a,b]],[.member (.inl b) (.possible (.oneOf [.inl a]))]⟩

theorem general_path : ¬Eligible impossibleDoc .consistency := by decide

theorem inconsistent (d : Directory) : ¬Ask.answer impossibleDoc d .consistency := by
  rintro ⟨f,h,u⟩
  have v := h f.point (.different [a,b]) (List.mem_singleton_self _)
  simp [Law.holds] at v
  obtain ⟨w,y,g,i,hi,e⟩ := u _ (List.mem_singleton_self _)
  obtain rfl := List.mem_singleton.mp hi
  exact v (((S5.rigid f a g).mpr e).symm)

theorem result (ok : Good a₀ d) (x : D) (m) :
    dispatch a₀ x impossibleDoc .consistency m = false := by
  have h : admissible impossibleDoc (Ask.consistency.roots impossibleDoc) := by
    refine ⟨ordinaryRole,noRoles,?_,?_⟩
    · simp [impossibleDoc,Law.simple]
    · simp [Ask.roots,Ask.operands,Document.roots,impossibleDoc,Fact.roots,Law.roots,
        OWL.pool,Concept.parts,Concept.safeAt]
  exact Bool.eq_false_iff.mpr fun e => inconsistent _ ((dispatch_correct ok x _ _ h m).mp e)

end Nominal
end ModalDL.Examples
