import ModalDL.Flatten

namespace ModalDL.DL
variable {s : Sig} {d : DataMap} {m : Nat}

/-- A flattened input, still containing the list of modal definitions. -/
structure Flat (s : Sig) (m : Nat) where
  task : Task s (Plain s m)
  body : Fin m → Plain s m

def compile (t : Input s) : Flat s (table t).length where
  task := t.map (flat (table t))
  body := fun i => flat (table t) ((table t).get i)

abbrev Flat.State (t : Flat s m) (d : DataMap) :=
  {l : Marked s d m // Laws t.task l.loc (plain l)}

def Flat.problem (t : Flat s m) (d : DataMap) : Problem.{1} s.names m where
  State := t.State d
  Obj := fun l => l.val.loc.Obj
  inhabited := fun l => l.val.loc.inhabited
  name := fun l => l.val.loc.rigid
  bits := fun l => l.val.bits
  body := fun l x i => plain l.val (t.body i) x
  actual := fun l => Required (plain l.val) t.task.here
  goal := fun l => Required (plain l.val) t.task.there

def recover (t : Flat s m) (d) (c : Cluster (t.problem d)) : Frame s d where
  World := c.World
  loc := fun w => (c.state w).val.loc
  ID := c.ID
  id := c.loc
  inj := c.injects
  rigid := c.rigid
  point := c.point

theorem recover_flat (t : Input s) (c : Cluster ((compile t).problem d))
    (a : Expr s) (ok : Occurs (table t) a) (w x) :
    plain (c.state w).val (flat (table t) a) x ↔ view (recover (compile t) d c) w a x := by
  apply flat_spec (table t) (recover (compile t) d c) (fun v => (c.state v).val.bits)
    _ a ok w x
  intro i v y ih
  exact (c.diamond v y i).trans (exists_congr (fun u => exists_congr fun z =>
    and_congr Iff.rfl (ih u z)))

/-- Every represented identity has a coordinate at every world. Its
membership in a designated presence class may still vary. -/
def Frame.Shared (f : Frame s d) :=
  ∀ w x v, ∃ y, f.id w x = f.id v y

theorem restore_at (t : Input s) (c : Cluster ((compile t).problem d)) :
    let f := recover (compile t) d c
    Valid t f ∧ ∃ w, Required (view f w) t.there := by
  let f := recover (compile t) d c
  have truth (a) (h : a ∈ t.roots) (w) := recover_flat t c a (root_occurs _ _ h) w
  refine ⟨⟨?_,?_⟩,c.witness,?_⟩
  · intro w
    exact (map_laws t (f.loc w) (view f w) (flat (table t)) (plain (c.state w).val)
      (fun a h => truth a h w)).mp (c.state w).property
  · exact (map_req t.here (view f f.point) (flat (table t)) (plain (c.state c.point).val)
      (fun _ h => truth _ (t.here_mem h) _)).mp c.here
  · exact (map_req t.there (view f c.witness) (flat (table t)) (plain (c.state c.witness).val)
      (fun _ h => truth _ (t.there_mem h) _)).mp c.there

theorem restore (t : Input s) (c : Cluster ((compile t).problem d)) : Holds t d :=
  ⟨_,restore_at t c⟩

/-- Interpret labels by truth in the given modal frame. This assignment
is used to prove completeness, never to search for a model. -/
noncomputable def mark (tab : List (Expr s)) (f : Frame s d) (w : f.World) :
    Marked s d tab.length := by
  classical
  exact ⟨f.loc w,fun x i => decide (∃ v y, f.id w x = f.id v y ∧ eval f (tab.get i) v y)⟩

theorem mark_true (tab : List (Expr s)) (f : Frame s d) (c : Expr s)
    (ok : Occurs tab c) (w x) :
    plain (mark tab f w) (flat tab c) x ↔ view f w c x := by
  exact flat_spec tab f (fun v => (mark tab f v).bits)
    (fun i u y _ => by simp only [mark,decide_eq_true_iff]) c ok w x

theorem expand_at (t : Input s) (f : Frame s d)
    (h : Valid t f ∧ ∃ w, Required (view f w) t.there) :
    ∃ c : Cluster ((compile t).problem d), f.Shared → (recover (compile t) d c).Shared := by
  obtain ⟨⟨laws,here⟩,u,there⟩ := h
  let l := mark (table t) f
  have truth (a) (ha : a ∈ t.roots) := mark_true (table t) f a (root_occurs _ _ ha)
  have good (w) : Laws (compile t).task (l w).loc (plain (l w)) :=
    (map_laws t (f.loc w) (view f w) (flat (table t)) (plain (l w))
      (fun _ ha => truth _ ha w)).mpr (laws w)
  refine ⟨{
    World := f.World
    state := fun w => ⟨l w,good w⟩
    ID := f.ID
    loc := f.id
    injects := f.inj
    rigid := f.rigid
    diamond := ?_
    point := f.point
    here := (map_req t.here (view f f.point) (flat (table t)) (plain (l f.point))
      (fun _ ha => truth _ (t.here_mem ha) _)).mpr here
    witness := u
    there := (map_req t.there (view f u) (flat (table t)) (plain (l u))
      (fun _ ha => truth _ (t.there_mem ha) _)).mpr there
  },fun g => g⟩
  intro w x i
  change (mark (table t) f w).bits x i = true ↔ _
  simp only [mark,decide_eq_true_iff]
  exact exists_congr fun v => exists_congr fun y => and_congr Iff.rfl
    (mark_true (table t) f _ (entry_occurs t i) v y).symm

theorem expand (t : Input s) (h : Holds t d) :
    Nonempty (Cluster ((compile t).problem d)) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨(expand_at t f hf).choose⟩

theorem compile_correct (t : Input s) (d : DataMap) :
    Holds t d ↔ Nonempty (Cluster ((compile t).problem d)) := by
  exact ⟨expand t,fun ⟨c⟩ => restore t c⟩

theorem finite_support (t : Input s) (d : DataMap) :
    Holds t d ↔ ∃ diagram, Nonempty (Samples ((compile t).problem d) diagram) := by
  rw [compile_correct,cluster_iff]
  exact exists_congr fun _ => Samples.exists_iff.symm

/-- The four questions. Consistency has no extra requirement. A failure
of subsumption can be witnessed at any world, even on an object absent
from the point. -/
structure Ontology (s : Sig) where
  input : Input s
  noGoal : input.there = []

namespace Ontology
variable (o : Ontology s) (dm : DataMap)

def consistent := ∃ f : Frame s dm, Valid o.input f
def satisfiable (c : Expr s) :=
  ∃ f : Frame s dm, Valid o.input f ∧ ∃ x, eval f c f.point x
def instanceOf (a : Fin s.names) (c : Expr s) :=
  ∀ f : Frame s dm, Valid o.input f → eval f c f.point ((f.loc f.point).rigid a)
def subclass (c e : Expr s) :=
  ∀ f : Frame s dm, Valid o.input f → ∀ w x, eval f c w x → eval f e w x

def actual (c : Expr s) : Input s := { o.input with here := c :: o.input.here }
def counter (a : Fin s.names) (c : Expr s) := o.actual (.conj (.nom (.inl a)) (.neg c))
def outside (c e : Expr s) : Input s := { o.input with there := [.conj c (.neg e)] }

theorem consistency_test : Holds o.input dm ↔ o.consistent dm := by
  constructor
  · rintro ⟨f,h,_⟩; exact ⟨f,h⟩
  · rintro ⟨f,h⟩
    exact ⟨f,h,f.point,by simp [o.noGoal,Required]⟩

theorem satisfiability_test (c : Expr s) :
    Holds (o.actual c) dm ↔ o.satisfiable dm c := by
  constructor
  · rintro ⟨f,⟨laws,req⟩,_⟩
    exact ⟨f,⟨fun w => ⟨(laws w).roles,(laws w).datas,(laws w).sub,(laws w).keys⟩,
      fun _ h => req _ (List.mem_cons_of_mem _ h)⟩,req c (List.mem_cons_self ..)⟩
  · rintro ⟨f,⟨laws,here⟩,atPoint⟩
    refine ⟨f,⟨fun w => ⟨(laws w).roles,(laws w).datas,(laws w).sub,(laws w).keys⟩,
      ?_⟩,f.point,by simp [actual,o.noGoal,Required]⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact atPoint
    · exact here _ h

theorem instance_test (a : Fin s.names) (c : Expr s) :
    Holds (o.counter a c) dm ↔ ¬ o.instanceOf dm a c := by
  simp [counter,satisfiability_test,satisfiable,instanceOf,eval,Local.rigid]

theorem subsumption_test (c e : Expr s) :
    Holds (o.outside c e) dm ↔ ¬ o.subclass dm c e := by
  constructor
  · rintro ⟨f,⟨laws,here⟩,w,req⟩ h
    obtain ⟨x,hc,he⟩ := req _ (List.mem_cons_self ..)
    exact he (h f ⟨fun u => ⟨(laws u).roles,(laws u).datas,(laws u).sub,(laws u).keys⟩,here⟩ w x hc)
  · intro h
    simp only [subclass,Classical.not_forall,Classical.not_imp] at h
    obtain ⟨f,⟨laws,here⟩,w,x,hc,he⟩ := h
    exact ⟨f,⟨fun u => ⟨(laws u).roles,(laws u).datas,(laws u).sub,(laws u).keys⟩,here⟩,w,
      by simpa [outside,Required,view,eval] using (show ∃ x, eval f c w x ∧ ¬eval f e w x from ⟨x,hc,he⟩)⟩

end Ontology
end ModalDL.DL
