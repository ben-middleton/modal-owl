import ModalDL.Presence.Profile
import ModalDL.Dispatch

/-! The only universal-role occurrence introduced by the direct path
is the new nonemptiness law. Prove its preservation separately from the
disjoint-union argument. Every permutation carries at least one present
object to a present object in the reconstructed world. -/
namespace ModalDL.Presence.Shortcut
open DL OWL Direct Direct.Surface
variable {s : Sig} {d : Directory} {o : Document s} {q : Ask s}

def core (o : Document s) : Document s :=
  ⟨o.laws.map lower,(compile o).facts⟩

theorem allowed (b : Bool) (c : Concept s) : allow b (guard c) ↔ allow b c := by
  have inner : allow b (body c) ↔ allow b c := by
    induction c generalizing b <;> simp [body,whenHere,E,allow, *]
  simp [guard,E,allow,inner]

theorem legal (g : Eligible o q) : Eligible (core o) (Presence.question q) := by
  constructor
  · simp only [core,List.forall_mem_map]
    intro l hl
    have h := g.laws l hl
    cases l <;> simp [permitted,lower,E,whenHere,allow,allowed] at h ⊢ <;> try assumption
    case inverseFunctional r => cases r <;> simp [Role.inv] at h ⊢
  · simp only [core,compile,List.forall_mem_append,List.forall_mem_map]
    refine ⟨fun _ _ => trivial,?_⟩
    intro a ha
    have h := g.facts a ha
    cases a <;> simp [Surface.actual,Presence.actual,allowed] at h ⊢ <;> exact h
  · have h := g.operands
    cases q <;> simp [Ask.operands,Presence.question,allowed] at h ⊢ <;> exact h

theorem source (o : Document s) (f : Frame s d.map) :
    (compile o).models d f ↔ (core o).models d f ∧ ∀ w, ∃ x, live f w x := by
  simp only [Document.models,core,compile,List.forall_mem_cons,Law.holds,truth,Local.rel,
    Role.eval,live,E,true_and,true_implies]
  exact ⟨fun ⟨h,k⟩ => ⟨⟨fun w => (h w).2,k⟩,fun w => (h w).1
    (Classical.choice (f.loc w).inhabited)⟩,
    fun ⟨⟨h,k⟩,t⟩ => ⟨fun w => ⟨fun _ => t w,h w⟩,k⟩⟩

theorem target (o : Document s) (l : Local (more s) d.map) :
    (document (compile o)).models d (one l) ↔
      (document (core o)).models d (one l) ∧ ∃ x, l.atom 0 x := by
  simp only [Document.models,core,compile,document,List.map_cons,List.forall_mem_append,
    List.forall_mem_cons,Surface.law,concept,old,E,Law.holds,truth,Local.rel,Role.eval,true_and,true_implies]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨fun w => ⟨(h w).1,(h w).2.2⟩,k⟩,(h ()).2.1 (Classical.choice l.inhabited)⟩
  · rintro ⟨⟨h,k⟩,t⟩
    exact ⟨fun w => ⟨(h w).1,fun _ => t,(h w).2⟩,k⟩

theorem direct (g : Eligible o q) (d : Directory) :
    (Presence.question q).kind.witness (Outer.answer (compile o) d (Presence.question q)) ↔
      ordinary (document (compile o)) d (Surface.question (Presence.question q)) := by
  rw [Outer.witness]
  have h := legal g
  constructor
  · rintro ⟨f,⟨_,hf⟩,u⟩
    obtain ⟨k,t⟩ := (source o f).mp hf
    obtain ⟨x,hx⟩ := t f.point
    exact ⟨_,(target o _).mpr ⟨(models_iff (Union.span f) h).mpr ⟨Union.equivalence f,k⟩,
      ⟨f.point,x⟩,hx⟩,Surface.forward (Union.span f) h u⟩
  · rintro ⟨a,ha,u⟩
    obtain ⟨k,x,hx⟩ := (target o a).mp ha
    let l : Model s d.map := ⟨a,fun _ i => Fin.elim0 i⟩
    have r : eqv l := (rules_iff l).mp (fun b hb => k.1 () b (List.mem_append_left _ hb))
    let i := Permutations.span l r
    refine ⟨Permutations.frame l r,⟨fun _ x _ => ⟨x,rfl⟩,
      (source o _).mpr ⟨((models_iff i h).mp k).2,?_⟩⟩,
      Surface.backward i h (fun y => ⟨y,rfl⟩) u⟩
    intro w
    obtain ⟨y,e⟩ := w.onto x
    refine ⟨y,(i.atoms 0 w y).mp ?_⟩
    change a.atom 0 (w.move y)
    rw [e]
    exact hx

end ModalDL.Presence.Shortcut
