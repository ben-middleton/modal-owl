import ModalDL.Direct.Axioms

namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig} {d : Directory}

/-- A counterexample to a subclass inclusion may occur away from the
point. On a one-world interpretation this is just a nonemptiness test. -/
def goal (d : Directory) (f : Frame s d.map) : Ask s → Prop
  | .consistency => True
  | .satisfiability c => ∃ x, truth d f c f.point x
  | .instanceOf a c => ¬truth d f c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∃ w x, truth d f c w x ∧ ¬truth d f e w x

theorem witness (o : Document s) (d : Directory) (q : Ask s) :
    q.kind.witness (q.answer o d) ↔ ∃ f, o.models d f ∧ goal d f q := by
  cases q <;> simp only [Ask.kind,Time.Kind.witness,Ask.answer,goal,id_eq,and_true,
    Classical.not_forall,not_imp,exists_prop]

def ordinary (o : Document s) (d : Directory) (q : Ask s) :=
  ∃ l : Local s d.map, o.models d (one l) ∧ goal d (one l) q

variable {o : Document s} {q : Ask s} {f : Frame s d.map} {l : Model s d.map}
  (e : Span f l)

include e

theorem member (c : Concept s) (h : allow false c) (a : Fin s.names) :
    truth d (one l.loc) (concept c) () (l.loc.rigid a) ↔
    truth d f c f.point ((f.loc f.point).rigid a) := by
  rw [Local.rigid,← e.actual]
  exact formula e c h f.point _

theorem forward (g : Eligible o q) (u : goal d f q) :
    goal d (one l.loc) (question q) := by
  have h := g.operands
  cases q <;> simp only [Ask.operands,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true] at h
  case consistency => trivial
  case satisfiability c =>
    obtain ⟨x,hx⟩ := u
    exact ⟨_,(formula e c h f.point x).mpr hx⟩
  case instanceOf a c => exact fun t => u ((member e c h a).mp t)
  case subclass c a =>
    obtain ⟨w,x,hx,hv⟩ := u
    exact ⟨(),_,(formula e c h.1 w x).mpr hx,fun t => hv ((formula e a h.2 w x).mp t)⟩

theorem backward (g : Eligible o q) (onto : ∀ y, ∃ x, e.put f.point x=y)
    (u : goal d (one l.loc) (question q)) : goal d f q := by
  have h := g.operands
  cases q <;> simp only [Ask.operands,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true] at h
  case consistency => trivial
  case satisfiability c =>
    obtain ⟨y,hy⟩ := u
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,(formula e c h f.point x).mp hy⟩
  case instanceOf a c => exact fun t => u ((member e c h a).mpr t)
  case subclass c a =>
    obtain ⟨_,y,hy,hv⟩ := u
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨f.point,x,(formula e c h.1 f.point x).mp hy,
      fun t => hv ((formula e a h.2 f.point x).mpr t)⟩

omit e

theorem direct (g : Eligible o q) (d : Directory) :
    q.kind.witness (q.answer o d) ↔ ordinary (document o) d (question q) := by
  rw [witness]
  constructor
  · rintro ⟨f,h,u⟩
    exact ⟨_,(models_iff (Union.span f) g).mpr ⟨Union.equivalence f,h⟩,forward (Union.span f) g u⟩
  · rintro ⟨a,h,u⟩
    let l : Model s d.map := ⟨a,fun _ i => Fin.elim0 i⟩
    have r : eqv l := (rules_iff l).mp (fun b hb => h.1 () b (List.mem_append_left _ hb))
    let i := Permutations.span l r
    exact ⟨_,((models_iff i g).mp h).2,backward i g (fun x => ⟨x,rfl⟩) u⟩

theorem accessible (g : Eligible o q) (d : Directory) :
    Access.test o d q ↔ ordinary (document o) d (question q) :=
  (Access.iff_witness ..).trans (direct g d)

end ModalDL.Direct.Surface
