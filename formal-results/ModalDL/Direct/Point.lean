import ModalDL.Direct.Emit

/-! For a translated ordinary query, the model of the facts and the
counterexample must be taken in the same interpretation. Asking for
nonemptiness at the point enforces that constraint. -/
namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig} {d : Directory}

def atPoint : Ask s → Ask s
  | .subclass c e => .satisfiability (.both c (.neg e))
  | q => q

theorem point_profile {o : Document s} {q : Ask s} (h : admissible o (q.roots o)) :
    admissible o ((atPoint q).roots o) := by
  cases q with
  | subclass c e =>
    obtain ⟨S,g⟩ := h
    refine ⟨S,g.toBase,g.roles,?_⟩
    have m := g.terms
    simp only [atPoint,Ask.roots,Ask.operands,OWL.pool,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.forall_mem_append,Concept.parts,List.forall_mem_cons,
      Concept.safeAt] at m ⊢
    exact ⟨m.1,trivial,m.2.1,trivial,m.2.2⟩
  | _ => exact h

variable (f : Frame (more s) d.map)

theorem restrict_truth (c : Concept s) (x) :
    truth d (one (f.loc f.point)) (concept c) () x ↔ truth d f (concept c) f.point x := by
  induction c generalizing x with
  | card op k r c ih => exact op.congr k (fun y => and_congr Iff.rfl (ih y))
  | neg _ ih => exact not_congr (ih x)
  | both _ _ ih jh => exact and_congr (ih x) (jh x)
  | either _ _ ih jh => exact or_congr (ih x) (jh x)
  | some _ c ih | possible c ih => exact exists_congr fun y => and_congr Iff.rfl (ih y)
  | only _ c ih | necessary c ih => exact forall_congr' fun y => imp_congr Iff.rfl (ih y)
  | _ => rfl

theorem restrict_law (a : Law s) :
    (law a).holds d (one (f.loc f.point)) () ↔ (law a).holds d f f.point := by
  cases a <;> simp only [law,Law.holds,Key.holds,List.pairwise_map,DL.Query.any_map,restrict_truth] <;> rfl

theorem restrict_models (o : Document s) (h : (document o).models d f) :
    (document o).models d (one (f.loc f.point)) := by
  constructor
  · intro _ a ha
    have g := h.1 f.point a ha
    rcases List.mem_append.mp ha with p|p
    · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with rfl|rfl|rfl <;> exact g
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp p
    exact (restrict_law f b).mpr g
  · intro a ha
    have g := h.2 a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b with
    | member i c => exact (restrict_truth f c _).mpr g
    | _ => exact g

theorem restrict_goal (q : Ask s) :
    goal d f (atPoint (question q)) ↔ goal d (one (f.loc f.point)) (question q) := by
  cases q with
  | consistency => rfl
  | satisfiability c => exact exists_congr fun x => (restrict_truth f c x).symm
  | instanceOf i c => exact not_congr (restrict_truth f c _).symm
  | subclass c e =>
    constructor
    · rintro ⟨x,h,g⟩
      exact ⟨(),x,(restrict_truth f c x).mpr h,fun v => g ((restrict_truth f e x).mp v)⟩
    · rintro ⟨_,x,h,g⟩
      exact ⟨x,(restrict_truth f c x).mp h,fun v => g ((restrict_truth f e x).mpr v)⟩

theorem one_world (o : Document s) (q : Ask s) (d : Directory) :
    let t := atPoint (question q)
    t.kind.witness (t.answer (document o) d) ↔ ordinary (document o) d (question q) := by
  dsimp only
  rw [witness]
  constructor
  · rintro ⟨f,h,g⟩
    exact ⟨_,restrict_models f o h,(restrict_goal f q).mp g⟩
  · rintro ⟨a,h,g⟩
    exact ⟨one a,h,(restrict_goal (one a) q).mpr g⟩

end ModalDL.Direct.Surface
