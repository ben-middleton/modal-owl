import ModalDL.Reduction

/-! When no modal slots remain, only the equality pattern of the
rigid names can link the actual facts to a separate counterexample.
Both ordinary calls keep all laws, including keys and nominals. -/
namespace ModalDL.Shortcut
open DL
variable {n m : Nat} {s : Sig} {d : DataMap}

def agreement (p : Problem n m) (a b : p.State) :=
  ∀ i j, p.name a i = p.name a j ↔ p.name b i = p.name b j

theorem unlabelled (p : Problem n m) (empty : m = 0) :
    Nonempty (Cluster p) ↔
    ∃ a b, p.actual a ∧ p.goal b ∧ agreement p a b := by
  constructor
  · rintro ⟨c⟩
    exact ⟨_,_,c.here,c.there,fun i j => ⟨c.same_names _ _ i j,c.same_names _ _ i j⟩⟩
  · rintro ⟨a,b,h,g,t⟩
    classical
    let z : Diagram n m :=
      ⟨fun i j => decide (p.name a i=p.name a j),fun i => p.bits a (p.name a i),fun _ => true⟩
    have no (i : Fin m) : False := by have := i.isLt; omega
    have ok (x : p.State) (e : agreement p x a) : Admits p z x :=
      ⟨fun i j => (e i j).trans decide_eq_true_iff.symm,
        fun _ => funext fun i => (no i).elim,fun _ i => (no i).elim,fun _ _ => rfl⟩
    apply cluster_iff.mpr
    refine ⟨z,?_⟩
    intro q _
    cases q with
    | point => exact ⟨a,ok a (fun _ _ => Iff.rfl),h⟩
    | goal => exact ⟨b,ok b (fun i j => (t i j).symm),g⟩
    | named _ i | other _ i => exact (no i).elim

theorem separate (p : Problem n m) (empty : m=0)
    (h : (∀ x, p.actual x) ∨ (∀ y, p.goal y) ∨ n ≤ 1) :
    Nonempty (Cluster p) ↔ (∃ a, p.actual a) ∧ (∃ b, p.goal b) := by
  rw [unlabelled p empty]
  constructor
  · exact fun ⟨a,b,g,k,_⟩ => ⟨⟨a,g⟩,⟨b,k⟩⟩
  · rintro ⟨⟨a,g⟩,⟨b,k⟩⟩
    rcases h with z|z|z
    · exact ⟨b,b,z b,k,fun _ _ => Iff.rfl⟩
    · exact ⟨a,a,g,z a,fun _ _ => Iff.rfl⟩
    · refine ⟨a,b,g,k,?_⟩
      intro i j
      have e : i = j := Fin.ext (by omega)
      simp [e]

def dropGoal {C : Type} (t : Task s C) := {t with there := []}
def dropPoint {C : Type} (t : Task s C) := {t with here := []}

theorem lawGoal {C : Type} {t : Task s C} {a : Local s d} {v : C → a.Obj → Prop} :
    Laws (dropGoal t) a v ↔ Laws t a v :=
  ⟨fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩,fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩⟩

theorem lawPoint {C : Type} {t : Task s C} {a : Local s d} {v : C → a.Obj → Prop} :
    Laws (dropPoint t) a v ↔ Laws t a v :=
  ⟨fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩,fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩⟩

theorem here (u : Flat s m) (d : DataMap) :
    (∃ a, (u.problem d).actual a) ↔ Ordinary (dropGoal u.task) d :=
  ⟨fun ⟨a,h⟩ => ⟨a.val,lawGoal.mpr a.property,h,by simp [Required,dropGoal]⟩,
    fun ⟨a,g,h,_⟩ => ⟨⟨a,lawGoal.mp g⟩,h⟩⟩

theorem there (u : Flat s m) (d : DataMap) :
    (∃ a, (u.problem d).goal a) ↔ Ordinary (dropPoint u.task) d :=
  ⟨fun ⟨a,h⟩ => ⟨a.val,lawPoint.mpr a.property,by simp [Required,dropPoint],h⟩,
    fun ⟨a,g,_,h⟩ => ⟨⟨a,lawPoint.mp g⟩,h⟩⟩

theorem plain (t : Input s) (d : DataMap) (z : (table t).length=0)
    (h : t.here=[] ∨ t.there=[] ∨ s.names ≤ 1) :
    Holds t d ↔ Ordinary (dropGoal (compile t).task) d ∧ Ordinary (dropPoint (compile t).task) d := by
  rw [compile_correct,← here,← there]
  apply separate _ z
  rcases h with h|h|h
  · exact .inl fun _ _ a => by simp [compile,DL.Task.map,h] at a
  · exact .inr (.inl fun _ _ a => by simp [compile,DL.Task.map,h] at a)
  · exact .inr (.inr h)

theorem actual (t : Input s) (d : DataMap) (z : (table t).length=0) (h : t.there=[]) :
    Holds t d ↔ Ordinary (compile t).task d := by
  rw [plain t d z (.inr (.inl h))]
  have e : (compile t).task.there=[] := by simp [compile,DL.Task.map,h]
  constructor
  · exact fun ⟨⟨a,g,k,_⟩,_⟩ => ⟨a,lawGoal.mp g,k,by simp [Required,e]⟩
  · exact fun ⟨a,g,k,v⟩ => ⟨⟨a,lawGoal.mpr g,k,by simp [Required,dropGoal]⟩,
    ⟨a,lawPoint.mpr g,by simp [Required,dropPoint],v⟩⟩

theorem classify (t : Input s) (d : DataMap) (z : (table t).length=0)
    (h : t.here=[] ∨ s.names ≤ 1) (consistent : ∃ f : Frame s d, Valid t f) :
    Holds t d ↔ Ordinary (dropPoint (compile t).task) d := by
  rw [plain t d z (h.imp_right Or.inr)]
  apply and_iff_right
  obtain ⟨f,l,u⟩ := consistent
  let b := mark (table t) f f.point
  have agree (a) (k : a ∈ t.roots) := mark_true (table t) f a (root_occurs _ _ k) f.point
  exact ⟨b,lawGoal.mpr ((map_laws t _ (view f f.point) _ (DL.plain b) agree).mpr (l _)),
    (map_req t.here (view f f.point) _ (DL.plain b) (fun _ e => agree _ (t.here_mem e))).mpr u,
    by simp [Required,dropGoal]⟩

end ModalDL.Shortcut
