import ModalDL.OWL.Questions

/-! Arbitrary S5 accessibility before passage to a cluster. Membership
in the current world and identity across worlds are distinct tests.
The interpretation of a law is required at each accessible world,
and the interpretation of all facts at the chosen point. -/
namespace ModalDL.OWL.Access
open DL
variable {s : Sig} {d : Directory} {f : Frame s d.map}
  (r : S5.Access f)

def read : Concept s → (w : f.World) → (f.loc w).Obj → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .atom i, w, x => (f.loc w).atom i x
  | .oneOf l, w, x => ∃ a ∈ l, x = (f.loc w).name a
  | .neg c, w, x => ¬read c w x
  | .both c e, w, x => read c w x ∧ read e w x
  | .either c e, w, x => read c w x ∨ read e w x
  | .some a c, w, x => ∃ y, (f.loc w).rel a x y ∧ read c w y
  | .only a c, w, x => ∀ y, (f.loc w).rel a x y → read c w y
  | .value a i, w, x => (f.loc w).rel a x ((f.loc w).name i)
  | .self a, w, x => (f.loc w).rel a x x
  | .card op k a c, w, x => op.holds k (fun y => (f.loc w).rel a x y ∧ read c w y)
  | .dataSome p i, w, x => ∃ v, (f.loc w).row x p v ∧ d.mem i v
  | .dataOnly p i, w, x => ∀ v, (f.loc w).row x p v → d.mem i v
  | .dataValue p i, w, x => (f.loc w).row x p (d.literal i)
  | .dataCard op k p i, w, x => op.holds k (fun v => (f.loc w).row x p v ∧ i.accepts d v)
  | .possible c, w, x => ∃ v y, r.rel w v ∧ f.id w x = f.id v y ∧ read c v y
  | .necessary c, w, x => ∀ v y, r.rel w v → f.id w x = f.id v y → read c v y

def law (w : f.World) : Law s → Prop
  | .sub c e => ∀ x, read r c w x → read r e w x
  | .equivalent cs => cs.Pairwise (fun c e => ∀ x, read r c w x ↔ read r e w x)
  | .disjoint cs => cs.Pairwise (fun c e => ∀ x, read r c w x → ¬read r e w x)
  | .disjointUnion i cs =>
      (∀ x, (f.loc w).atom i x ↔ ∃ c ∈ cs, read r c w x) ∧
      cs.Pairwise (fun c e => ∀ x, read r c w x → ¬read r e w x)
  | .domain a c => ∀ x y, (f.loc w).rel a x y → read r c w x
  | .range a c => ∀ x y, (f.loc w).rel a x y → read r c w y
  | .dataDomain p c => ∀ x v, (f.loc w).row x p v → read r c w x
  | .key k => k.holds (f.loc w) (fun c x => read r c w x)
  | a => a.holds d f w

def fact : Fact s → Prop
  | .member i c => read r c f.point ((f.loc f.point).name i)
  | a => a.holds d f

def models (o : Document s) :=
  (∀ w, r.rel f.point w → ∀ l ∈ o.laws, law r w l) ∧ (∀ a ∈ o.facts, fact r a)

theorem restrict_read (a : Concept s) (w : (S5.restrict r).World) (x) :
    read r a w.val x ↔ truth d (S5.restrict r) a w x := by
  induction a generalizing w x with
  | neg _ ih => exact not_congr (ih w x)
  | both _ _ ih jh => exact and_congr (ih w x) (jh w x)
  | either _ _ ih jh => exact or_congr (ih w x) (jh w x)
  | some _ _ ih => exact exists_congr fun y => and_congr Iff.rfl (ih w y)
  | only _ _ ih => exact forall_congr' fun y => imp_congr Iff.rfl (ih w y)
  | card op k _ _ ih => exact op.congr k (fun y => and_congr Iff.rfl (ih w y))
  | possible a ih =>
    constructor
    · rintro ⟨v,y,h,e,g⟩
      exact ⟨⟨v,r.trans w.property h⟩,y,e,(ih ⟨v,r.trans w.property h⟩ y).mp g⟩
    · rintro ⟨v,y,e,g⟩
      exact ⟨v.val,y,r.trans (r.symm w.property) v.property,e,(ih v y).mpr g⟩
  | necessary a ih =>
    constructor
    · intro h v y e
      exact (ih v y).mp (h _ _ (r.trans (r.symm w.property) v.property) e)
    · intro h v y hy e
      exact (ih ⟨v,r.trans w.property hy⟩ y).mpr (h ⟨v,r.trans w.property hy⟩ y e)
  | _ => rfl

theorem restrict_law (w : (S5.restrict r).World) (l : Law s) :
    law r w.val l ↔ l.holds d (S5.restrict r) w := by
  have e : (fun c x => read r c w.val x) = (fun c x => truth d (S5.restrict r) c w x) :=
    funext fun c => funext fun x => propext (restrict_read r c w x)
  have h (c x) := congrFun (congrFun e c) x
  cases l <;> simp only [law,Law.holds,h,e] <;> rfl

theorem restrict_fact (a : Fact s) :
    fact r a ↔ a.holds d (S5.restrict r) := by
  cases a with
  | member i c => exact restrict_read r c (S5.restrict r).point _
  | _ => rfl

theorem restrict_models (o : Document s) :
    models r o ↔ o.models d (S5.restrict r) := by
  refine and_congr ⟨?_,?_⟩ (forall_congr' fun a => imp_congr Iff.rfl (restrict_fact r a))
  · exact fun h w l hl => (restrict_law r w l).mp (h w.val w.property l hl)
  · exact fun h w hw l hl => (restrict_law r ⟨w,hw⟩ l).mpr (h ⟨w,hw⟩ l hl)

def total (f : Frame s d.map) : S5.Access f where
  rel _ _ := True
  refl _ := trivial
  symm _ := trivial
  trans _ _ := trivial

theorem all (f : Frame s d.map) (w v) : (total f).rel w v := trivial

theorem total_read (f : Frame s d.map) (c : Concept s) (w x) :
    read (total f) c w x ↔ truth d f c w x := by
  induction c generalizing w x with
  | card op k a c ih => exact op.congr k (fun y => and_congr Iff.rfl (ih w y))
  | _ => simp only [read,truth, *,all,true_and,true_implies]

theorem total_law (f : Frame s d.map) (w) (l : Law s) :
    law (total f) w l ↔ l.holds d f w := by
  cases l <;> simp only [law,Law.holds,total_read]

theorem total_models (f : Frame s d.map) (o : Document s) :
    models (total f) o ↔ o.models d f := by
  have e (a : Fact s) : fact (total f) a ↔ a.holds d f := by
    cases a with
    | member => exact total_read ..
    | _ => rfl
  simp only [models,Document.models,total_law,e,all,true_implies]


/-- An occurrence required by a positive test or an entailment counterexample. -/
def goal : Ask s → Prop
  | .consistency => True
  | .satisfiability c => ∃ x, read r c f.point x
  | .instanceOf a c => ¬read r c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∃ w, r.rel f.point w ∧
      ∃ x, read r c w x ∧ ¬read r e w x

def test (o : Document s) (d : Directory) (q : Ask s) :=
  ∃ (f : Frame s d.map) (r : S5.Access f), models r o ∧ goal r q

theorem iff_witness (o : Document s) (d : Directory) (q : Ask s) :
    test o d q ↔ q.kind.witness (q.answer o d) := by
  cases q with
  | consistency =>
    exact ⟨fun ⟨_,r,h,_⟩ => ⟨_,(restrict_models r o).mp h⟩,
      fun ⟨f,h⟩ => ⟨f,total f,(total_models f o).mpr h,trivial⟩⟩
  | satisfiability c =>
    exact ⟨fun ⟨_,r,h,x,p⟩ => ⟨_,(restrict_models r o).mp h,x,
      (restrict_read r c (S5.restrict r).point x).mp p⟩,
      fun ⟨f,h,x,p⟩ => ⟨f,total f,(total_models f o).mpr h,x,(total_read ..).mpr p⟩⟩
  | instanceOf a c =>
    constructor
    · rintro ⟨_,r,h,k⟩ ans
      exact k ((restrict_read r c (S5.restrict r).point _).mpr
        (ans _ ((restrict_models r o).mp h)))
    · simp only [Ask.kind,Time.Kind.witness,Ask.answer,Classical.not_forall,not_imp]
      rintro ⟨f,h,g⟩
      exact ⟨f,total f,(total_models f o).mpr h,fun p => g ((total_read ..).mp p)⟩
  | subclass c e =>
    constructor
    · rintro ⟨_,r,h,w,hw,x,p,g⟩ ans
      exact g ((restrict_read r e ⟨w,hw⟩ x).mpr
        (ans _ ((restrict_models r o).mp h) ⟨w,hw⟩ x ((restrict_read r c ⟨w,hw⟩ x).mp p)))
    · simp only [Ask.kind,Time.Kind.witness,Ask.answer,Classical.not_forall,not_imp]
      rintro ⟨f,h,w,x,p,g⟩
      exact ⟨f,total f,(total_models f o).mpr h,w,trivial,x,(total_read ..).mpr p,
        fun k => g ((total_read ..).mp k)⟩

theorem ordinary (o : Document s) (d : Directory) (q : Ask s) :
    test o d q ↔ Target.Consistent d.map (Target.reduce ((q.question o).test (q.ontology o))) :=
  (iff_witness ..).trans (q.reduction o d)

end ModalDL.OWL.Access
