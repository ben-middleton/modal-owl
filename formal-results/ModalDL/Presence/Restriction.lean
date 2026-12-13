import ModalDL.Presence.Semantics

/-! Embed the occurrence semantics used in the lower bounds. Require
every person to be present, and test modal operands only at occurrences.
The relativization leaves the old class and property names unchanged. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

def relative : Concept s → Concept s
  | .neg c => .neg (relative c)
  | .both c e => .both (relative c) (relative e)
  | .either c e => .either (relative c) (relative e)
  | .some r c => .some r (relative c)
  | .only r c => .only r (relative c)
  | .card op k r c => .card op k r (relative c)
  | .possible c => .possible (.both .top (relative c))
  | .necessary c => .necessary (.either (.neg .top) (relative c))
  | c => c

def relativeLaw : Law s → Law s
  | .sub c e => .sub (relative c) (relative e)
  | .equivalent cs => .equivalent (cs.map relative)
  | .disjoint cs => .disjoint (cs.map relative)
  | .disjointUnion i cs => .disjointUnion i (cs.map relative)
  | .domain r c => .domain r (relative c)
  | .range r c => .range r (relative c)
  | .dataDomain r c => .dataDomain r (relative c)
  | .key k => .key (k.map relative)
  | l => l

def relativeFact : Fact s → Fact s
  | .member a c => .member a (relative c)
  | a => a

def relativeAsk : Ask s → Ask s
  | .consistency => .consistency
  | .satisfiability c => .satisfiability (relative c)
  | .instanceOf a c => .instanceOf a (relative c)
  | .subclass c e => .subclass (relative c) (relative e)

def relativeDoc (o : Document s) : Document s :=
  ⟨o.laws.map relativeLaw,o.facts.map relativeFact⟩

structure Carrier (f : Frame s d.map) (w : f.World) where
  l : Local s d.map
  val : l.Obj → (f.loc w).Obj
  inj : ∀ x y, val x = val y → x = y
  into : ∀ x, live f w (val x)
  onto : ∀ y, live f w y → ∃ x, val x = y
  person : ∀ a, val (l.name a) = (f.loc w).name a
  atom : ∀ i x, l.atom i x ↔ (f.loc w).atom (i+1) (val x)
  rel : ∀ r x y, l.rel r x y ↔ (f.loc w).rel r (val x) (val y)
  row : ∀ p x z, l.row x p z ↔ (f.loc w).row (val x) p z

abbrev View (f : Frame s d.map) := ∀ w, Carrier f w

section Transfer
variable {f : Frame s d.map} (v : View f)

def frame : Frame s d.map where
  World := f.World
  loc w := (v w).l
  ID := f.ID
  id w x := f.id w ((v w).val x)
  inj w x y h := (v w).inj x y (f.inj w _ _ h)
  rigid w u a := by
    simp only [Local.rigid,Carrier.person]
    exact f.rigid w u a
  point := f.point

private theorem equal (w x y) : x = y ↔ (v w).val x = (v w).val y :=
  ⟨congrArg _,(v w).inj _ _⟩

private theorem name (w a) :
    (v w).val ((v w).l.rigid a) = (f.loc w).rigid a := (v w).person _

private theorem count {w} {a : (v w).l.Obj → Prop} {b : (f.loc w).Obj → Prop}
    (h : ∀ x, a x ↔ b ((v w).val x)) (onlyLive : ∀ y, b y → live f w y) (k) :
    Count k a ↔ Count k b :=
  count_transport k _ (v w).inj h (fun y hy => (v w).onto y (onlyLive y hy))

theorem view_body (c : Concept s) (w) (x : (v w).l.Obj) :
    truth d (frame v) c w x ↔ holdsAt d f (relative c) w ((v w).val x) := by
  have here := (v w).into x
  induction c generalizing w x with
  | top => exact iff_true_intro here |>.symm
  | bot => rfl
  | atom i => exact ((v w).atom i x).trans (and_iff_right here).symm
  | oneOf as =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    exact (equal v w x ((v w).l.name a)).trans (by rw [(v w).person])
  | neg c ih => exact not_congr (ih w x here)
  | both c e ih jh => exact and_congr (ih w x here) (jh w x here)
  | either c e ih jh => exact or_congr (ih w x here) (jh w x here)
  | self r => exact ((v w).rel r x x).trans (and_iff_right here).symm
  | value r a =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    have h := (v w).into ((v w).l.name a)
    rw [(v w).person] at h
    exact ((v w).rel r x ((v w).l.name a)).trans (by rw [(v w).person,and_iff_left h])
  | dataSome p r =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    exact exists_congr fun z => and_congr ((v w).row p x z) Iff.rfl
  | dataOnly p r =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    exact forall_congr' fun z => imp_congr ((v w).row p x z) Iff.rfl
  | dataValue p i => exact ((v w).row p x _).trans (and_iff_right here).symm
  | dataCard op k p r =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    exact op.congr k fun z => and_congr ((v w).row p x z) Iff.rfl
  | some r c ih =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    constructor
    · rintro ⟨y,e,h⟩
      exact ⟨_,((v w).rel r x y).mp e,(v w).into y,(ih w y ((v w).into y)).mp h⟩
    · rintro ⟨y,e,hy,h⟩
      obtain ⟨z,rfl⟩ := (v w).onto y hy
      exact ⟨z,((v w).rel r x z).mpr e,(ih w z hy).mpr h⟩
  | only r c ih =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    constructor
    · intro h y e hy
      obtain ⟨z,rfl⟩ := (v w).onto y hy
      exact (ih w z hy).mp (h z (((v w).rel r x z).mpr e))
    · exact fun h y e => (ih w y ((v w).into y)).mpr (h _ (((v w).rel r x y).mp e) ((v w).into y))
  | card op k r c ih =>
    simp only [truth,relative,holdsAt,and_iff_right here]
    have eq (k) := count v (w:=w)
      (a:=fun y => (v w).l.rel r x y ∧ truth d (frame v) c w y)
      (b:=fun y => (f.loc w).rel r ((v w).val x) y ∧ member d f (relative c) w y)
      (fun y => and_congr ((v w).rel r x y)
        ((ih w y ((v w).into y)).trans (and_iff_right ((v w).into y)).symm))
      (fun _ h => h.2.1) k
    cases op with
    | minimum => exact eq k
    | maximum => exact not_congr (eq _)
    | exact => exact and_congr (eq _) (not_congr (eq _))
  | possible c ih =>
    simp only [truth,relative,holdsAt]
    constructor
    · rintro ⟨u,y,e,h⟩
      exact ⟨u,_,e,(v u).into y,(ih u y ((v u).into y)).mp h⟩
    · rintro ⟨u,y,e,hy,h⟩
      obtain ⟨z,rfl⟩ := (v u).onto y hy
      exact ⟨u,z,e,(ih u z hy).mpr h⟩
  | necessary c ih =>
    simp only [truth,relative,holdsAt]
    constructor
    · intro h u y e
      by_cases hy : live f u y
      · obtain ⟨z,rfl⟩ := (v u).onto y hy
        exact Or.inr ((ih u z hy).mp (h u z e))
      · exact Or.inl hy
    · exact fun h u y e => (ih u y ((v u).into y)).mpr
        ((h u _ e).resolve_left (fun no => no ((v u).into y)))

theorem view_member (c : Concept s) (w) (x : (v w).l.Obj) :
    truth d (frame v) c w x ↔ member d f (relative c) w ((v w).val x) :=
  (view_body v c w x).trans (and_iff_right ((v w).into x)).symm

private theorem paths (w rs) (x y : (v w).l.Obj) :
    walk (v w).l.rel rs x y ↔ path f w rs ((v w).val x) ((v w).val y) := by
  induction rs generalizing x with
  | nil => exact equal v w _ _
  | cons r rs ih =>
    constructor
    · rintro ⟨z,e,h⟩
      exact ⟨_,⟨(v w).into x,((v w).rel _ _ _).mp e,(v w).into z⟩,(ih z).mp h⟩
    · rintro ⟨z,⟨_,e,hz⟩,h⟩
      obtain ⟨u,rfl⟩ := (v w).onto z hz
      exact ⟨u,((v w).rel _ _ _).mpr e,(ih u).mpr h⟩

private theorem funct (w r) :
    Functional ((v w).l.rel r) ↔ functional f w r := by
  rw [←atMostOne]
  have eq (x) := count v (w:=w) (a:=(v w).l.rel r x)
      (b:=fun y => (f.loc w).rel r ((v w).val x) y ∧ live f w y)
      (fun y => ((v w).rel r x y).trans (and_iff_left ((v w).into y)).symm) (fun _ h => h.2) 2
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := (v w).onto y hy
    exact mt (eq x).mpr (h x)
  · exact fun h x => mt (eq x).mp (h _ ((v w).into x))

private theorem everywhere (w) (p : (f.loc w).Obj → Prop) :
    (∀ x, live f w x → p x) ↔ ∀ x, p ((v w).val x) := by
  refine ⟨fun h x => h _ ((v w).into x),?_⟩
  intro h x hx
  obtain ⟨y,rfl⟩ := (v w).onto x hx
  exact h y

private theorem pair (w) (p : (f.loc w).Obj → (f.loc w).Obj → Prop) :
    (∀ x y, live f w x → live f w y → p x y) ↔ ∀ x y, p ((v w).val x) ((v w).val y) := by
  refine ⟨fun h x y => h _ _ ((v w).into x) ((v w).into y),?_⟩
  intro h x y hx hy
  obtain ⟨a,rfl⟩ := (v w).onto x hx
  obtain ⟨b,rfl⟩ := (v w).onto y hy
  exact h a b

private theorem view_key (w) (k : Key s (Concept s)) :
    (Law.key k).holds d (frame v) w ↔ key d f w (k.map relative) := by
  have nx (z) : live f w ((f.loc w).rigid z) := name v w z ▸ (v w).into ((v w).l.rigid z)
  simp only [Law.holds,key,Key.map,Key.holds,view_member]
  change (∀ a b, member d f (relative k.cls) w ((v w).val ((v w).l.rigid a)) →
     member d f (relative k.cls) w ((v w).val ((v w).l.rigid b)) →
     (∀ r ∈ k.obj, ∃ z, (v w).l.rel r ((v w).l.rigid a) ((v w).l.rigid z) ∧
       (v w).l.rel r ((v w).l.rigid b) ((v w).l.rigid z)) →
     (∀ p ∈ k.dat, ∃ z, (v w).l.row ((v w).l.rigid a) p z ∧ (v w).l.row ((v w).l.rigid b) p z) →
     (v w).l.rigid a = (v w).l.rigid b) ↔ _
  simp only [(v w).rel,(v w).row,equal v w,name,nx,true_and]


private theorem subsumes (w) (c : Concept s) (p : (f.loc w).Obj → Prop) :
    (∀ x, member d f c w x → p x) ↔ ∀ x, member d f c w ((v w).val x) → p ((v w).val x) := by
  refine ⟨fun h x => h _,?_⟩
  intro h x hx
  obtain ⟨y,rfl⟩ := (v w).onto x (present f c w x hx)
  exact h y hx

private theorem loc (w : f.World) : (frame v).loc w = (v w).l := rfl

theorem view_law (w) (l : Law s) : l.holds d (frame v) w ↔ law d f w (relativeLaw l) := by
  cases l
  case key => exact view_key v _ _
  case functional => exact funct v _ _
  case inverseFunctional r =>
    have eq : (fun x y => (v w).l.rel r y x) = (v w).l.rel r.inv :=
      funext fun x => funext fun y => propext (Role.inverse _ _ _ _).symm
    simp only [Law.holds,loc v,eq,relativeLaw,law,funct v]
  all_goals simp only [Law.holds,relativeLaw,law,List.pairwise_map,view_member,loc v,paths v,(v w).rel,(v w).row,
    equal v w,name v,Functional]
  all_goals try rfl
  case sub => exact (subsumes v _ _ _).symm
  case equivalent cs =>
    simp only [←pairs_iff]
    refine forall_congr' fun z => forall_congr' fun _ => ⟨?_,fun h x => h _⟩
    intro h x
    exact ⟨(subsumes v w (relative z.1) _).mpr (fun y => (h y).mp) x,
      (subsumes v w (relative z.2) _).mpr (fun y => (h y).mpr) x⟩
  case disjoint => simp only [←pairs_iff,subsumes v]
  case disjointUnion i cs =>
    have exists_map (x) : (∃ c ∈ cs.map relative, member d f c w x) ↔
        ∃ c ∈ cs, member d f (relative c) w x := by
      constructor
      · rintro ⟨c,hc,k⟩
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
        exact ⟨a,ha,k⟩
      · exact fun ⟨a,ha,k⟩ => ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,k⟩
    simp only [←pairs_iff,subsumes v,exists_map]
    apply and_congr_left
    intro _
    constructor
    · intro h x
      constructor
      · rintro ⟨hx,_,ax⟩
        obtain ⟨y,rfl⟩ := (v w).onto x hx
        exact (h y).mp (((v w).atom _ _).mpr ax)
      · rintro ⟨c,hc,yes⟩
        obtain ⟨y,rfl⟩ := (v w).onto x (present f _ _ _ yes)
        exact ⟨(v w).into y,(v w).into y,((v w).atom _ _).mp ((h y).mpr ⟨c,hc,yes⟩)⟩
    · exact fun h x => ((v w).atom _ x).trans
        ((and_iff_right ((v w).into x)).symm.trans ((and_iff_right ((v w).into x)).symm.trans (h _)))
  case chain | sameRoles | disjointRoles | inverse | symmetric | asymmetric =>
    simp only [←pairs_iff,pair v]
  case reflexive | irreflexive => rw [everywhere v]
  case different => simp only [Ne,equal v w,name v]
  case transitive =>
    constructor
    · intro h x y z hx hy hz
      obtain ⟨a,rfl⟩ := (v w).onto x hx
      obtain ⟨b,rfl⟩ := (v w).onto y hy
      obtain ⟨c,rfl⟩ := (v w).onto z hz
      exact h a b c
    · exact fun h x y z => h _ _ _ ((v w).into x) ((v w).into y) ((v w).into z)
  case domain =>
    rw [everywhere v]
    constructor
    · rintro h x ⟨y,e,hy⟩
      obtain ⟨z,rfl⟩ := (v w).onto y hy
      exact h x z e
    · exact fun h x y e => h x ⟨_,e,(v w).into y⟩
  case range =>
    rw [everywhere v]
    constructor
    · intro h x y e hy
      obtain ⟨z,rfl⟩ := (v w).onto y hy
      exact h x z e
    · exact fun h x y e => h x _ e ((v w).into y)
  case dataSub | dataRange | sameData | disjointData =>
    try
      simp only [←pairs_iff]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
    constructor
    · intro h x y hx
      obtain ⟨a,rfl⟩ := (v w).onto x hx
      exact h a y
    · exact fun h x y => h _ y ((v w).into x)
  case dataDomain =>
    constructor
    · intro h x y e hx
      obtain ⟨a,rfl⟩ := (v w).onto x hx
      exact h a y e
    · exact fun h x y e => h _ y e ((v w).into x)
  case dataFunctional =>
    constructor
    · intro h x y z hx
      obtain ⟨a,rfl⟩ := (v w).onto x hx
      exact h a y z
    · exact fun h x y z => h _ y z ((v w).into x)


theorem view_fact (a : Fact s) : a.holds d (frame v) ↔ fact d f (relativeFact a) := by
  cases a with
  | member a c =>
    apply (view_member v c f.point ((v f.point).l.name a)).trans
    rw [(v f.point).person]; rfl
  | edge b a r e =>
    apply iff_congr _ Iff.rfl
    apply ((v f.point).rel r ((v f.point).l.name a) ((v f.point).l.name e)).trans
    rw [(v f.point).person,(v f.point).person]
  | datum b a p i =>
    apply iff_congr _ Iff.rfl
    apply ((v f.point).row p ((v f.point).l.name a) (d.literal i)).trans
    rw [(v f.point).person]

theorem view_models (shared : f.Shared) (o : Document s) :
    o.models d (frame v) ↔ Models (relativeDoc o) d f := by
  have dom : Domains f := by
    constructor
    · intro w
      exact ⟨_,(v w).into (Classical.choice (v w).l.inhabited)⟩
    · intro a
      rw [←(v f.point).person]
      exact (v f.point).into _
  simp only [Models,relativeDoc,List.forall_mem_map,Document.models,view_law,view_fact,dom,shared,true_and]
  rfl

end Transfer

def Everywhere {dm} (f : Frame s dm) := ∀ w a, live f w ((f.loc w).name a)

def restrict (f : Frame s d.map) (dom : Domains f) (all : Everywhere f) : View f :=
  fun w => {
    l := {
      Obj := {x // live f w x}
      inhabited := (dom.1 w).elim fun x h => ⟨⟨x,h⟩⟩
      name := fun a => ⟨_,all w a⟩
      atom := fun i x => (f.loc w).atom (i+1) x.val
      edges := fun i x y => (f.loc w).edges i x.val y.val
      row := fun x => (f.loc w).row x.val
      bottom := fun x => (f.loc w).bottom x.val }
    val := Subtype.val
    inj := fun _ _ => Subtype.ext
    into := Subtype.property
    onto := fun y hy => ⟨⟨y,hy⟩,rfl⟩
    person := fun _ => rfl
    atom := fun _ _ => Iff.rfl
    rel := by intro r x y; cases r <;> rfl
    row := fun _ _ _ => Iff.rfl }

/-- Pad an arbitrary old frame out to all its identities, without
creating any new present object. -/
noncomputable def coordinate (f : Frame s d.map) (w) (i : f.ID) : (f.loc w).Obj := by
  classical
  exact if e : ∃ x, f.id w x = i then e.choose else Classical.choice (f.loc w).inhabited

theorem coordinate_at (f : Frame s d.map) (w x) :
    coordinate f w (f.id w x) = x := by
  have e : ∃ y, f.id w y = f.id w x := ⟨x,rfl⟩
  rw [coordinate,dif_pos e]
  exact f.inj w _ _ e.choose_spec

noncomputable def full (f : Frame s d.map) : Frame s d.map where
  World := f.World
  ID := f.ID
  id _ i := i
  inj _ _ _ := id
  point := f.point
  loc w := {
    Obj := f.ID
    inhabited := ⟨f.id w (Classical.choice (f.loc w).inhabited)⟩
    name a := f.id w ((f.loc w).name a)
    atom := fun i y => match i with
      | 0 => ∃ x, f.id w x = y
      | j+1 => (f.loc w).atom j (coordinate f w y)
    edges r x y := (f.loc w).edges r (coordinate f w x) (coordinate f w y)
    row x := (f.loc w).row (coordinate f w x)
    bottom _ := (f.loc w).bottom _ }
  rigid := f.rigid

noncomputable def identity (f : Frame s d.map) : View (full f) :=
  fun w => {
    l := f.loc w
    val := f.id w
    inj := f.inj w
    into := fun x => ⟨x,rfl⟩
    onto := fun _ h => h
    person := fun _ => rfl
    atom := by
      intro i x
      change _ ↔ (f.loc w).atom i (coordinate f w (f.id w x))
      rw [coordinate_at]
    rel := by
      intro r x y
      cases r <;> simp [Local.rel,Role.eval,full,coordinate_at]
    row := by
      intro p x z
      change _ ↔ (f.loc w).row (coordinate f w (f.id w x)) p z
      rw [coordinate_at] }

theorem full_models (f : Frame s d.map) (o : Document s) :
    o.models d f ↔ Models (relativeDoc o) d (full f) :=
  view_models (identity f) (fun _ x _ => ⟨x,rfl⟩) o

theorem full_member (f : Frame s d.map) (c) (w x) :
    truth d f c w x ↔ member d (full f) (relative c) w (f.id w x) :=
  view_member (identity f) c w x

end ModalDL.Presence
