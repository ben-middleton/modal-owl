import ModalDL.Presence.Compile
import ModalEL.Retraction

/-! Extend a public model to an ordinary one by pulling role interpretations
back along a retraction onto each present domain. No identity or placement
is changed. In particular, a missing name does not become an alias. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

section Padding
variable (f : Frame s d.map)

def named (w : f.World) (x : (f.loc w).Obj) := ∃ a, x = (f.loc w).rigid a

noncomputable def pick (w : f.World) :=
  ModalOWL.retract (live f w) (named f w)

noncomputable def pad : Frame s d.map :=
  { f with loc := fun w =>
      { f.loc w with
        atom := fun i x => match i with
          | 0 => live f w x
          | j+1 => member d f (.atom j) w x
        edges := fun i x y => (f.loc w).edges i ((pick f w).toFun x) ((pick f w).toFun y)
        row := fun x => (f.loc w).row ((pick f w).toFun x)
        bottom := fun _ => (f.loc w).bottom _ } }

private theorem pad_live (w) (x) : live (pad f) w x ↔ live f w x := Iff.rfl

private theorem pad_rel (w) (r) (x y) :
    ((pad f).loc w).rel r x y ↔ (f.loc w).rel r ((pick f w).toFun x) ((pick f w).toFun y) := by
  cases r <;> rfl

private theorem pad_row (w) (p) (x z) :
    ((pad f).loc w).row x p z ↔ (f.loc w).row ((pick f w).toFun x) p z := Iff.rfl

private theorem pad_edge (w) (r) (x y) (hx : live f w x) (hy : live f w y) :
    ((pad f).loc w).rel r x y ↔ (f.loc w).rel r x y := by
  rw [pad_rel,(pick f w).fix x hx,(pick f w).fix y hy]

theorem pad_body (c : Concept s) (w x) :
    holdsAt d (pad f) c w x ↔ holdsAt d f c w x := by
  induction c generalizing w x with
  | top | bot | oneOf _ => rfl
  | atom i =>
    change (live f w x ∧ member d f (.atom i) w x) ↔ _
    exact ⟨fun h => h.2.2,fun h => ⟨h.1,h.1,h⟩⟩
  | neg _ ih => exact not_congr (ih _ _)
  | both _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | either _ _ ih jh => exact or_congr (ih _ _) (jh _ _)
  | possible c ih | necessary c ih =>
    simp only [holdsAt,pad_live,ih]
    rfl
  | self r =>
    exact and_congr_right fun h => pad_edge f w r x x h h
  | value r a =>
    apply and_congr_right
    intro hx
    exact and_congr_left (fun hy => pad_edge f w r x _ hx hy)
  | some r c ih =>
    simp only [holdsAt,pad_live,ih]
    exact and_congr_right fun hx => exists_congr fun y =>
      and_congr_left fun hy => pad_edge f w r x y hx hy.1
  | only r c ih =>
    simp only [holdsAt,pad_live,ih]
    refine and_congr_right fun hx => forall_congr' fun y => ⟨?_,?_⟩
    · exact fun h e hy => h ((pad_edge f w r x y hx hy).mpr e) hy
    · exact fun h e hy => h ((pad_edge f w r x y hx hy).mp e) hy
  | card op k r c ih =>
    simp only [holdsAt,pad_live,ih]
    exact and_congr_right fun hx => op.congr k fun y =>
      and_congr_left fun hy => pad_edge f w r x y hx hy.1
  | dataSome | dataOnly | dataValue | dataCard =>
    simp only [holdsAt,pad_live,pad_row]
    exact and_congr_right fun h => by rw [(pick f w).fix x h]

theorem pad_member (c : Concept s) (w x) :
    member d (pad f) c w x ↔ member d f c w x :=
  and_congr Iff.rfl (pad_body ..)

private theorem pad_path (w) (dom : Domains f) (rs) (x y) :
    walk ((pad f).loc w).rel rs x y →
      path f w rs ((pick f w).toFun x) ((pick f w).toFun y) := by
  induction rs generalizing x with
  | nil => exact fun e => congrArg (pick f w).toFun e
  | cons _ _ ih =>
    rintro ⟨z,xz,tail⟩
    have inDom := (pick f w).into (dom.1 w)
    exact ⟨_,⟨inDom x,(pad_rel f w _ x z).mp xz,inDom z⟩,ih z tail⟩


/-- A common raw key target can be projected to a present named object.
The first subject already supplies such an object whenever a key fires. -/
private theorem pad_key (dom : Domains f) (w) (k : Key s (Concept s)) :
    key d f w k → (lower (.key k)).holds d (pad f) w := by
  simp only [lower,Law.holds,Key.map,Key.holds,guard_truth,pad_member,pad_rel,pad_row]
  intro h a b ha hb obj dat
  have ax := (pick f w).fix _ (present f k.cls w _ ha)
  have bx := (pick f w).fix _ (present f k.cls w _ hb)
  rw [ax,bx] at obj dat
  apply h a b ha hb _ dat
  intro r hr
  obtain ⟨z,xz,yz⟩ := obj r hr
  have someNamed : ∃ x, live f w x ∧ named f w x :=
    ⟨_,present f k.cls w _ ha,a,rfl⟩
  let target := (f.loc w).rigid z
  obtain ⟨u,eq⟩ := (pick f w).preserves someNamed target ⟨z,rfl⟩
  refine ⟨u,?_⟩
  rw [←eq]
  exact ⟨(pick f w).into (dom.1 w) _,xz,yz⟩

private theorem pad_functional (w) (r : Role s) :
    functional f w r → functional (pad f) w r := by
  intro h x hx count
  apply h x hx
  exact count_mono (fun y hy => ⟨(pad_edge f w r x y hx hy.2).mp hy.1,hy.2⟩) count

theorem pad_law (dom : Domains f) (w) (l : Law s) :
    law d f w l → (lower l).holds d (pad f) w := by
  have p := (pick f w).into (dom.1 w)
  cases l
  case key => exact pad_key f dom w _
  case functional | inverseFunctional => exact pad_functional f w _
  all_goals simp only [lower,Law.holds,law,guard_truth,guard_union,List.pairwise_map,
    when_here,truth,Functional,pad_member,pad_rel,pad_row,pad_live]
  all_goals try exact id
  case chain => exact fun h x y walk => h _ _ (p x) (p y) (pad_path f w dom _ x y walk)
  case sameRoles | disjointRoles => exact fun h => h.imp (fun g x y => g _ _ (p x) (p y))
  case inverse | symmetric | asymmetric => exact fun h x y => h _ _ (p x) (p y)
  case domain =>
    rintro h x ⟨hx,y,e,hy⟩
    rw [(pick f w).fix x hx,(pick f w).fix y hy] at e
    exact h x hx ⟨y,e,hy⟩
  case range =>
    intro h x hx y e hy
    rw [(pick f w).fix x hx,(pick f w).fix y hy] at e
    exact h x hx y e hy
  case reflexive | irreflexive => exact fun h x => h _ (p x)
  case transitive => exact fun h x y z => h _ _ _ (p x) (p y) (p z)
  case dataSub | dataRange => exact fun h x y => h _ y (p x)
  case sameData | disjointData => exact fun h => h.imp (fun g x y => g _ y (p x))
  case dataDomain =>
    intro h x v e hx
    rw [(pick f w).fix x hx] at e
    exact h x v e hx
  case dataFunctional => exact fun h x y z => h _ y z (p x)

theorem pad_fact (dom : Domains f) (a : Fact s) :
    fact d f a ↔ (actual a).holds d (pad f) := by
  cases a with
  | member a c => exact ((guard_truth (pad f) c _ _).trans (pad_member f c _ _)).symm
  | edge b a r e =>
    exact iff_congr (pad_edge f _ r _ _ (dom.2 a) (dom.2 e)).symm Iff.rfl
  | datum b a p i =>
    apply iff_congr _ Iff.rfl
    symm
    apply (pad_row f f.point p ((f.loc f.point).name a) (d.literal i)).trans
    rw [(pick f f.point).fix _ (dom.2 a)]

theorem pad_model (o : Document s) : Models o d f → Outer.model (compile o) d (pad f) := by
  rw [Outer.model,setup]
  rintro ⟨shared,dom,laws,facts⟩
  exact ⟨shared,dom,fun w l hl => pad_law f dom w l (laws w l hl),
    fun a ha => (pad_fact f dom a).mp (facts a ha)⟩

end Padding

/-- The public and compiled inputs agree on all four Boolean problems. -/
theorem compile_correct (o : Document s) (q : Ask s) (d : Directory) :
    Outer.answer (compile o) d (question q) ↔ answer o d q := by
  have put (f : Frame s d.map) (c : Concept s) (w x) :
      truth d (pad f) (guard c) w x ↔ member d f c w x :=
    (guard_truth _ _ _ _).trans (pad_member f c w x)
  cases q with
  | consistency =>
    exact ⟨fun ⟨f,h⟩ => ⟨f,restrict_model o f h⟩,fun ⟨f,h⟩ => ⟨pad f,pad_model f o h⟩⟩
  | satisfiability c =>
    exact ⟨fun ⟨f,h,x,hx⟩ => ⟨f,restrict_model o f h,x,(guard_truth f c _ _).mp hx⟩,
      fun ⟨f,h,x,hx⟩ => ⟨pad f,pad_model f o h,x,(put f c _ _).mpr hx⟩⟩
  | instanceOf a c =>
    exact ⟨fun h f g => (put f c _ _).mp (h _ (pad_model f o g)),
      fun h f g => (guard_truth f c _ _).mpr (h f (restrict_model o f g))⟩
  | subclass c e =>
    exact ⟨fun h f g w x hx => (put f e w x).mp (h (pad f) (pad_model f o g) w x ((put f c w x).mpr hx)),
      fun h f g w x hx => (guard_truth f e w x).mpr
        (h f (restrict_model o f g) w x ((guard_truth f c w x).mp hx))⟩

end ModalDL.Presence
