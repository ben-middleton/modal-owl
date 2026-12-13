import ModalDL.OWL.Questions

/-! An S5 cluster has a shared identity space and nonempty local
domains. Predicate zero records presence. An object can satisfy a Boolean
or modal operand even at a world where it is absent. Inclusion tests,
class witnesses, property endpoints and key participants are local. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

def live {dm} (f : Frame s dm) (w : f.World) := (f.loc w).atom 0

def Domains {dm} (f : Frame s dm) :=
  (∀ w, ∃ x, live f w x) ∧
  (∀ a : Person s, live f f.point ((f.loc f.point).name a))

def holdsAt (d : Directory) (f : Frame s d.map) :
    Concept s → (w : f.World) → (f.loc w).Obj → Prop
  | .top, w, x => live f w x
  | .bot, _, _ => False
  | .atom i, w, x => live f w x ∧ (f.loc w).atom (i+1) x
  | .oneOf as, w, x => live f w x ∧ ∃ a ∈ as, x = (f.loc w).name a
  | .neg c, w, x => ¬holdsAt d f c w x
  | .both c e, w, x => holdsAt d f c w x ∧ holdsAt d f e w x
  | .either c e, w, x => holdsAt d f c w x ∨ holdsAt d f e w x
  | .some r c, w, x => live f w x ∧ ∃ y, (f.loc w).rel r x y ∧ live f w y ∧ holdsAt d f c w y
  | .only r c, w, x => live f w x ∧ ∀ y, (f.loc w).rel r x y → live f w y → holdsAt d f c w y
  | .value r a, w, x => live f w x ∧ (f.loc w).rel r x ((f.loc w).name a) ∧ live f w ((f.loc w).name a)
  | .self r, w, x => live f w x ∧ (f.loc w).rel r x x
  | .card op k r c, w, x => live f w x ∧ op.holds k (fun y => (f.loc w).rel r x y ∧ live f w y ∧ holdsAt d f c w y)
  | .dataSome p r, w, x => live f w x ∧ ∃ v, (f.loc w).row x p v ∧ d.mem r v
  | .dataOnly p r, w, x => live f w x ∧ ∀ v, (f.loc w).row x p v → d.mem r v
  | .dataValue p i, w, x => live f w x ∧ (f.loc w).row x p (d.literal i)
  | .dataCard op k p r, w, x => live f w x ∧ op.holds k (fun v => (f.loc w).row x p v ∧ r.accepts d v)
  | .possible c, w, x => ∃ u y, f.id w x = f.id u y ∧ holdsAt d f c u y
  | .necessary c, w, x => ∀ u y, f.id w x = f.id u y → holdsAt d f c u y

/-- The union of the local domains, expressed in rigid identities.
Unused coordinates of a solver model contribute no objects. -/
def somewhere {dm} (f : Frame s dm) (i : f.ID) :=
  ∃ w x, f.id w x = i ∧ live f w x

def extension (d : Directory) (f : Frame s d.map) (c : Concept s) (w) (i : f.ID) :=
  somewhere f i ∧ ∃ x, f.id w x = i ∧ holdsAt d f c w x

theorem complement (f : Frame s d.map) (total : f.Shared) (c : Concept s) (w i) :
    extension d f (.neg c) w i ↔ somewhere f i ∧ ¬extension d f c w i := by
  constructor
  · rintro ⟨dom,x,hx,h⟩
    refine ⟨dom,?_⟩
    rintro ⟨_,y,hy,g⟩
    exact h (f.inj w y x (hy.trans hx.symm) ▸ g)
  · rintro ⟨dom,h⟩
    obtain ⟨u,x,rfl,hx⟩ := dom
    have dom : somewhere f (f.id u x) := ⟨u,x,rfl,hx⟩
    obtain ⟨y,e⟩ := total u x w
    exact ⟨dom,y,e.symm,fun g => h ⟨dom,y,e.symm,g⟩⟩

/-- The local test applied at class axioms, facts, keys and queries. -/
def member (d : Directory) (f : Frame s d.map) (c : Concept s) (w x) :=
  live f w x ∧ holdsAt d f c w x

theorem present (f : Frame s d.map) (c : Concept s) (w x) (h : member d f c w x) :
    live f w x := h.1

theorem local_extension (f : Frame s d.map) (c : Concept s) (w x) :
    member d f c w x ↔ live f w x ∧ extension d f c w (f.id w x) := by
  constructor
  · exact fun ⟨hx,h⟩ => ⟨hx,⟨w,x,rfl,hx⟩,x,rfl,h⟩
  · exact fun ⟨hx,_,y,e,h⟩ => ⟨hx,f.inj w _ _ e ▸ h⟩

theorem universal_nominal (f : Frame s d.map) (w x a) :
    member d f (.some .top (.oneOf [a])) w x ↔ live f w x ∧ live f w ((f.loc w).name a) := by
  simp [member,holdsAt,Local.rel,Role.eval]

theorem modal_nominal (f : Frame s d.map) (w x a) :
    let one : Concept s := .oneOf [.inl a]
    (member d f (.possible one) w x ↔ member d f one w x) ∧
    (member d f (.necessary one) w x ↔
      member d f one w x ∧ member d f (.necessary .top) w x) := by
  simp only [member,holdsAt,List.mem_singleton,exists_eq_left,and_self,and_self_left]
  constructor
  · refine ⟨?_,fun ⟨h,e⟩ => ⟨h,w,x,rfl,h,e⟩⟩
    rintro ⟨hx,u,_,e,_,rfl⟩
    exact ⟨hx,f.inj w _ _ (e.trans (f.rigid u w a))⟩
  · constructor
    · exact fun ⟨hx,h⟩ => ⟨⟨hx,(h w x rfl).2⟩,hx,fun u y e => (h u y e).1⟩
    · rintro ⟨⟨hx,rfl⟩,_,h⟩
      exact ⟨hx,fun u y e => ⟨h u y e,f.inj u _ _ (e.symm.trans (f.rigid w u a))⟩⟩

def path {dm} (f : Frame s dm) (w : f.World) :=
  walk (fun r x y => live f w x ∧ (f.loc w).rel r x y ∧ live f w y)

def key (d : Directory) (f : Frame s d.map) (w : f.World) (k : Key s (Concept s)) :=
  let l := f.loc w
  ∀ a b, member d f k.cls w (l.rigid a) → member d f k.cls w (l.rigid b) →
    (∀ r ∈ k.obj, ∃ z, live f w (l.rigid z) ∧ l.rel r (l.rigid a) (l.rigid z) ∧
      l.rel r (l.rigid b) (l.rigid z)) →
    (∀ p ∈ k.dat, ∃ z, l.row (l.rigid a) p z ∧ l.row (l.rigid b) p z) → l.rigid a = l.rigid b

def functional {dm} (f : Frame s dm) (w : f.World) (r : Role s) :=
  ∀ x, live f w x → ¬Count 2 (fun y => (f.loc w).rel r x y ∧ live f w y)

def law (d : Directory) (f : Frame s d.map) (w : f.World) : Law s → Prop
  | .sub c e => ∀ x, member d f c w x → member d f e w x
  | .equivalent cs => cs.Pairwise (fun c e => ∀ x, member d f c w x ↔ member d f e w x)
  | .disjoint cs => cs.Pairwise (fun c e => ∀ x, member d f c w x → ¬member d f e w x)
  | .disjointUnion i cs =>
      (∀ x, member d f (.atom i) w x ↔ ∃ c ∈ cs, member d f c w x) ∧
      cs.Pairwise (fun c e => ∀ x, member d f c w x → ¬member d f e w x)
  | .chain rs r => ∀ x y, live f w x → live f w y → path f w rs x y → (f.loc w).rel r x y
  | .sameRoles rs => rs.Pairwise (fun r t => ∀ x y, live f w x → live f w y →
      ((f.loc w).rel r x y ↔ (f.loc w).rel t x y))
  | .disjointRoles rs => rs.Pairwise (fun r t => ∀ x y, live f w x → live f w y →
      (f.loc w).rel r x y → ¬(f.loc w).rel t x y)
  | .inverse r t => ∀ x y, live f w x → live f w y → ((f.loc w).rel r x y ↔ (f.loc w).rel t y x)
  | .domain r c => ∀ x, live f w x → (∃ y, (f.loc w).rel r x y ∧ live f w y) → member d f c w x
  | .range r c => ∀ x, live f w x → ∀ y, (f.loc w).rel r x y → live f w y → member d f c w y
  | .functional r => functional f w r
  | .inverseFunctional r => functional f w r.inv
  | .reflexive r => ∀ x, live f w x → (f.loc w).rel r x x
  | .irreflexive r => ∀ x, live f w x → ¬(f.loc w).rel r x x
  | .symmetric r => ∀ x y, live f w x → live f w y → (f.loc w).rel r x y → (f.loc w).rel r y x
  | .asymmetric r => ∀ x y, live f w x → live f w y → (f.loc w).rel r x y → ¬(f.loc w).rel r y x
  | .transitive r => ∀ x y z, live f w x → live f w y → live f w z →
      (f.loc w).rel r x y → (f.loc w).rel r y z → (f.loc w).rel r x z
  | .dataSub p q => ∀ x v, live f w x → (f.loc w).row x p v → (f.loc w).row x q v
  | .sameData ps => ps.Pairwise (fun p q => ∀ x v, live f w x → ((f.loc w).row x p v ↔ (f.loc w).row x q v))
  | .disjointData ps => ps.Pairwise (fun p q => ∀ x v, live f w x → (f.loc w).row x p v → ¬(f.loc w).row x q v)
  | .dataDomain p c => ∀ x v, (f.loc w).row x p v → live f w x → member d f c w x
  | .dataRange p i => ∀ x v, live f w x → (f.loc w).row x p v → d.mem i v
  | .dataFunctional p => ∀ x y z, live f w x → (f.loc w).row x p y → (f.loc w).row x p z → y = z
  | .key k => key d f w k
  | .same as => as.Pairwise (fun a b => (f.loc w).rigid a = (f.loc w).rigid b)
  | .different as => as.Pairwise (fun a b => (f.loc w).rigid a ≠ (f.loc w).rigid b)

def fact (d : Directory) (f : Frame s d.map) : Fact s → Prop
  | .member a c => member d f c f.point ((f.loc f.point).name a)
  | .edge b a r e => (f.loc f.point).rel r ((f.loc f.point).name a) ((f.loc f.point).name e) ↔ b = true
  | .datum b a p i => (f.loc f.point).row ((f.loc f.point).name a) p (d.literal i) ↔ b = true

def Models (o : Document s) (d : Directory) (f : Frame s d.map) :=
  f.Shared ∧ Domains f ∧ (∀ w, ∀ l ∈ o.laws, law d f w l) ∧ (∀ a ∈ o.facts, fact d f a)

def answer (o : Document s) (d : Directory) : Ask s → Prop
  | .consistency => ∃ f, Models o d f
  | .satisfiability c => ∃ f, Models o d f ∧ ∃ x, member d f c f.point x
  | .instanceOf a c => ∀ f, Models o d f → member d f c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∀ f, Models o d f → ∀ w x, member d f c w x → member d f e w x

end ModalDL.Presence
