import ModalEL.PointedOWL
import ModalEL.Retraction

/-! Public S4 semantics. Each local carrier has a slot for every rigid identity.
Its actual domain is the nonempty subset `live`. A slot outside that subset
cannot witness a class, role restriction, chain or key. The coding reserves
atom 0 for this subset, uses odd indices for source predicates, and leaves
positive even indices free for range markers. These coordinates impose no
restrictions on the choices of predicates or domains. -/
namespace ModalEL.Presence
open Pointed
variable {v : Vocabulary} {m : Nat} {d : DataMap (v.sig m)}

def live (f : Frame (v.sig m) d) (w : f.World) := (f.loc w).atom 0

/-- The point and its generated cone are the relevant worlds. -/
def Domains (f : Frame (v.sig m) d) (w : f.World) :=
  (∀ u, f.acc w u → ∃ x, live f u x) ∧
  ∀ a : Fin v.rigid, live f w ((f.loc w).name (.inl a))

def eval (f : Frame (v.sig m) d) : Expr v → (w : f.World) → (f.loc w).Obj → Prop
  | .top, w, x => live f w x
  | .bot, _, _ => False
  | .atom i, w, x => live f w x ∧ (f.loc w).atom (2*i+1) x
  | .nom a, w, x => live f w x ∧ x = (f.loc w).name a
  | .conj c e, w, x => eval f c w x ∧ eval f e w x
  | .someR r c, w, x => live f w x ∧ ∃ y, (f.loc w).rel r x y ∧ eval f c w y
  | .self r, w, x => live f w x ∧ (f.loc w).rel r x x
  | .dataSome p t, w, x => live f w x ∧ ∃ z, (f.loc w).dataRel p x z ∧ (liftRange t).holds d z
  | .diamond c, w, x => live f w x ∧ f.poss (fun u y => eval f c u y) w x

theorem exists_here (f : Frame (v.sig m) d) (c : Expr v) (w x) (h : eval f c w x) :
    live f w x := by
  induction c <;> simp only [eval] at h
  all_goals first | exact h | exact h.1 | contradiction | apply_assumption; exact h.1

theorem diamond_refl (f : Frame (v.sig m) d) (c : Expr v) (w x)
    (h : eval f c w x) : eval f (.diamond c) w x :=
  ⟨exists_here f c w x h,f.poss_refl _ w x h⟩

theorem diamond_idem (f : Frame (v.sig m) d) (c : Expr v) (w x) :
    eval f (.diamond (.diamond c)) w x ↔ eval f (.diamond c) w x := by
  refine ⟨?_,diamond_refl f _ w x⟩
  rintro ⟨hx,u,hu,y,e,_,h⟩
  exact ⟨hx,(f.poss_idem (eval f c) w x).mp ⟨u,hu,y,e,h⟩⟩

theorem diamond_nominal (f : Frame (v.sig m) d) (a : Fin v.rigid) (w x) :
    eval f (.diamond (.nom (.inl a))) w x ↔ eval f (.nom (.inl a)) w x := by
  refine ⟨?_,fun h => ⟨h.1,f.poss_refl _ w x h⟩⟩
  rintro ⟨hx,u,_,y,e,_,rfl⟩
  exact ⟨hx,f.inj w (e.trans (f.rigid u w a))⟩

theorem universal_nominal (f : Frame (v.sig m) d) (a : Individual v) (w x) :
    eval f (hasObjectValue .top a) w x ↔ live f w x ∧ live f w ((f.loc w).name a) := by
  simp [hasObjectValue,eval,Local.rel]

def path (f : Frame (v.sig m) d) (w : f.World) :=
  walk (fun r x y => live f w x ∧ (f.loc w).rel r x y ∧ live f w y)

def law (f : Frame (v.sig m) d) (w : f.World) : Statement v → Prop
  | .sub c e => ∀ x, eval f c w x → eval f e w x
  | .chain rs r => ∀ x y, live f w x → live f w y → path f w rs x y → (f.loc w).rel r x y
  | .range r c => ∀ x y, live f w x → live f w y → (f.loc w).rel r x y → eval f c w y
  | .equivRoles rs => ∀ r ∈ rs, ∀ q ∈ rs, ∀ x y, live f w x → live f w y →
      (f.loc w).rel r x y → (f.loc w).rel q x y
  | .dsub p q => ∀ x z, live f w x → (f.loc w).dataRel p x z → (f.loc w).dataRel q x z
  | .drange p t => ∀ x z, live f w x → (f.loc w).dataRel p x z → (liftRange t).holds d z
  | .functional p => ∀ x y z, live f w x → (f.loc w).dataRel p x y → (f.loc w).dataRel p x z → y = z
  | .key c rs ds => ∀ x y, eval f c w x → eval f c w y → (f.loc w).named x → (f.loc w).named y →
      (∀ r ∈ rs, ∃ z, live f w z ∧ (f.loc w).named z ∧ (f.loc w).rel r x z ∧ (f.loc w).rel r y z) →
      (∀ p ∈ ds, ∃ z, (f.loc w).dataRel p x z ∧ (f.loc w).dataRel p y z) → x = y

/-- Normalize the necessary part only. Same and different compare identities
even at a world where the corresponding public singletons are empty. -/
def holds (f : Frame (v.sig m) d) (w : f.World) (k : OWLAxiom v) : Prop :=
  match k with
  | .classMember a c => eval f c w ((f.loc w).name a)
  | .objectAssertion .. | .dataAssertion .. | .negativeObjectAssertion .. | .negativeDataAssertion .. |
    .sameIndividuals .. | .differentIndividuals .. => Pointed.holds k f w
  | _ => ∀ u, f.acc w u → ∀ s ∈ k.normalize, law f u s

def Models (ks : List (OWLAxiom v)) (f : Frame (v.sig m) d) (w : f.World) :=
  Domains f w ∧ ∀ k ∈ ks, holds f w k

def Entails (o : OWLSource v) (scope : Scope) (d : DataMap (v.sig m)) :=
  ∀ (f : Frame _ d) w, Models o.axioms f w →
    scope.atWorld f w (fun u => ∀ x, eval f o.lhs u x → eval f o.rhs u x)

def E : Expr v := .atom 0

def guard : Expr v → Expr v
  | .top => E
  | .bot => .bot
  | .atom i => .conj E (.atom (2*i+1))
  | .nom a => .conj E (.nom a)
  | .conj c e => .conj (guard c) (guard e)
  | .someR r c => .conj E (.someR r (guard c))
  | .self r => .conj E (.self r)
  | .dataSome p t => .conj E (.dataSome p t)
  | .diamond c => .conj E (.diamond (guard c))

theorem guard_eval (f : Frame (v.sig m) d) (c : Expr v) (w x) :
    (guard c).eval f w x ↔ eval f c w x := by
  induction c generalizing w x <;> simp [guard,Expr.eval,E,eval,live,Frame.poss, *]

def marker (tab : List (Expr v)) (c : Expr v) := 2 * tab.idxOf c + 2

def lower (tab : List (Expr v)) : Statement v → List (Statement v)
  | .sub c e => [.sub (guard c) (guard e)]
  | .range r c => [.range r (.atom (marker tab c)),.sub (.conj E (.atom (marker tab c))) (guard c)]
  | .key c rs ds => [.key (guard c) rs ds]
  | k => [k]

def translate (tab : List (Expr v)) (k : OWLAxiom v) : List (OWLAxiom v) :=
  match k with
  | .classMember a c => [.classMember a (guard c)]
  | .objectAssertion .. | .dataAssertion .. | .negativeObjectAssertion .. | .negativeDataAssertion .. |
    .sameIndividuals .. | .differentIndividuals .. => [k]
  | _ => (k.normalize.flatMap (lower tab)).map OWLAxiom.core

def setup (v : Vocabulary) : List (OWLAxiom v) :=
  .core (.sub .top (.someR .top E)) ::
  (List.finRange v.rigid).map (fun i => .classMember (.inl i) E)

def compile (o : OWLSource v) : OWLSource v :=
  ⟨setup v ++ o.axioms.flatMap (translate o.normalize.expressions),guard o.lhs,guard o.rhs⟩

theorem setup_iff (f : Frame (v.sig m) d) (w : f.World) :
    (∀ k ∈ setup v, Pointed.holds k f w) ↔ Domains f w := by
  simp only [setup,List.forall_mem_cons,List.forall_mem_map,Pointed.holds,OWLAxiom.trueAt,
    Statement.trueAt,E,Expr.eval,Local.rel,Domains,live,mem_indices,true_implies,true_and]
  exact and_congr ⟨fun h u hu => h u hu (Classical.choice (f.inhabited u)),fun h u hu _ => h u hu⟩ Iff.rfl


private theorem forget_path (f : Frame (v.sig m) d) (w) (rs) (x y) :
    path f w rs x y → walk (f.loc w).rel rs x y := by
  induction rs generalizing x with
  | nil => exact id
  | cons _ _ ih =>
    rintro ⟨z,⟨_,h,_⟩,tail⟩
    exact ⟨z,h,ih z tail⟩

theorem restrict_law (f : Frame (v.sig m) d) (tab) (w) (s : Statement v) :
    (∀ k ∈ lower tab s, k.trueAt f w) → law f w s := by
  cases s <;> simp only [lower,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Statement.trueAt,Ax.holds,guard_eval,law,E,Expr.eval]
  case sub => exact id
  case range => exact fun h x y _ hy edge => h.2 y ⟨hy,h.1 x y edge⟩
  case chain => exact fun h x y _ _ e => h x y (forget_path f w _ x y e)
  case equivRoles => exact fun h a ha b hb x y _ _ => h a ha b hb x y
  case key =>
    intro h x y cx cy nx ny obj dat
    apply h x y cx cy nx ny _ dat
    intro r hr
    obtain ⟨z,_,nz,xz,yz⟩ := obj r hr
    exact ⟨z,nz,xz,yz⟩
  case functional => exact fun h x y z _ => h x y z
  all_goals exact fun h x y _ => h x y

private theorem restrict_axiom (f : Frame (v.sig m) d) (tab) (w) (k : OWLAxiom v) :
    (∀ a ∈ translate tab k, Pointed.holds a f w) → holds f w k := by
  cases k <;> simp only [translate,holds,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Pointed.holds,OWLAxiom.trueAt,guard_eval]
  all_goals first | exact id | exact fun h u hu s hs => restrict_law f tab u s fun k hk => h s hs k hk u hu

theorem restrict_model (o : OWLSource v) (f : Frame (v.sig m) d) (w) :
    (∀ a ∈ (compile o).axioms, Pointed.holds a f w) → Models o.axioms f w := by
  simp only [compile,List.forall_mem_append,List.forall_mem_flatMap,setup_iff,Models]
  exact fun h => ⟨h.1,fun k hk => restrict_axiom f _ w k (h.2 k hk)⟩


section Padding
variable (f : Frame (v.sig m) d) (tab : List (Expr v))

noncomputable def pick (w : f.World) := ModalOWL.retract (live f w) (f.loc w).named

/-- At a present object a range marker means the range expression. At all
other slots it is true, even for a universal or reflexive property. -/
def labels (w : f.World) (i : Nat) (x : (f.loc w).Obj) : Prop :=
  if i = 0 ∨ i % 2 = 1 then (f.loc w).atom i x else
    ∀ c ∈ tab, marker tab c = i → live f w x → eval f c w x

noncomputable def pad : Frame (v.sig m) d :=
  { f with loc := fun w =>
      { f.loc w with
        atom := labels f tab w
        op := fun i x y => (f.loc w).op i ((pick f w).toFun x) ((pick f w).toFun y)
        dp := fun i x => (f.loc w).dp i ((pick f w).toFun x) } }

private theorem marker_inj {c e : Expr v} (hc : c ∈ tab) (he : e ∈ tab)
    (eq : marker tab c = marker tab e) : c = e := by
  obtain ⟨i,hi,di⟩ := slot_spec hc
  obtain ⟨j,hj,dj⟩ := slot_spec he
  rw [slot,dif_pos hc] at hi
  rw [slot,dif_pos he] at hj
  have same : i = j := by
    rw [←Option.some.inj hi,←Option.some.inj hj]
    apply Fin.ext
    simp only
    unfold marker at eq
    omega
  exact di.symm.trans (same ▸ dj)

private theorem label_range (w) (x) (c) (hc : c ∈ tab) :
    ((pad f tab).loc w).atom (marker tab c) x ↔ (live f w x → eval f c w x) := by
  change labels f tab w _ x ↔ _
  rw [labels,if_neg (by unfold marker; omega)]
  exact ⟨fun h => h c hc rfl,fun h e he eq => (marker_inj tab he hc eq).symm ▸ h⟩

private theorem pad_live (w) (x) : live (pad f tab) w x ↔ live f w x := by
  change labels f tab w 0 x ↔ _
  rw [labels,if_pos (Or.inl rfl)]
  rfl

private theorem pad_rel (w) (r) (x y) :
    ((pad f tab).loc w).rel r x y ↔ (f.loc w).rel r ((pick f w).toFun x) ((pick f w).toFun y) := by
  cases r <;> rfl

private theorem pad_data (w) (p) (x z) :
    ((pad f tab).loc w).dataRel p x z ↔ (f.loc w).dataRel p ((pick f w).toFun x) z := by
  cases p <;> rfl

theorem pad_eval (c : Expr v) (w x) : eval (pad f tab) c w x ↔ eval f c w x := by
  induction c generalizing w x with
  | top => exact pad_live f tab w x
  | bot => rfl
  | nom _ => exact and_congr (pad_live f tab w x) Iff.rfl
  | atom i =>
    apply and_congr (pad_live f tab w x)
    change labels f tab w (2*i+1) x ↔ _
    rw [labels,if_pos (by omega)]
  | conj _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | diamond c ih =>
    simp only [eval,pad_live,Frame.poss,ih]
    rfl
  | self r =>
    simp only [eval,pad_live,pad_rel]
    exact and_congr_right fun h => by rw [(pick f w).fix x h]
  | dataSome p t =>
    simp only [eval,pad_live,pad_data]
    exact and_congr_right fun h => by rw [(pick f w).fix x h]
  | someR r c ih =>
    simp only [eval,pad_live,pad_rel,ih]
    apply and_congr_right
    intro hx
    rw [(pick f w).fix x hx]
    apply exists_congr
    intro y
    apply and_congr_left
    intro hy
    rw [(pick f w).fix y (exists_here f c w y hy)]

private theorem pad_path (w) (h : ∃ x, live f w x) (rs) (x y) :
    walk ((pad f tab).loc w).rel rs x y →
      path f w rs ((pick f w).toFun x) ((pick f w).toFun y) := by
  induction rs generalizing x with
  | nil => exact fun e => congrArg (pick f w).toFun e
  | cons _ _ ih =>
    rintro ⟨z,xz,tail⟩
    exact ⟨_,⟨(pick f w).into h x,(pad_rel f tab w _ x z).mp xz,(pick f w).into h z⟩,ih z tail⟩


private theorem pad_law (w) (h : ∃ x, live f w x) (s : Statement v) (inc : ∀ c ∈ s.classes, c ∈ tab) :
    law f w s → ∀ k ∈ lower tab s, k.trueAt (pad f tab) w := by
  have p := (pick f w).into h
  cases s <;> simp only [lower,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Statement.trueAt,Ax.holds,guard_eval,pad_eval,law,pad_rel,pad_data,E,Expr.eval]
  case sub => exact id
  case range r c =>
    have entry := label_range f tab w
    have hc := inc c (List.mem_cons_self ..)
    intro hcLaw
    constructor
    · intro x y edge
      apply (entry y c hc).mpr
      intro hy
      rw [(pick f w).fix y hy] at edge
      exact hcLaw _ y (p x) hy edge
    · intro y hy
      exact (entry y c hc).mp hy.2 ((pad_live f tab w y).mp hy.1)
  case chain => exact fun a x y e => a _ _ (p x) (p y) (pad_path f tab w h _ x y e)
  case equivRoles => exact fun a r hr q hq x y => a r hr q hq _ _ (p x) (p y)
  case key c rs ds =>
    intro a x y cx cy nx ny obj dat
    have hx := exists_here f c w x cx
    have hy := exists_here f c w y cy
    rw [(pick f w).fix x hx,(pick f w).fix y hy] at obj dat
    apply a x y cx cy nx ny _ dat
    intro r hr
    obtain ⟨z,nz,xz,yz⟩ := obj r hr
    exact ⟨_,p z,(pick f w).preserves ⟨x,hx,nx⟩ z nz,xz,yz⟩
  case functional => exact fun a x y z => a _ y z (p x)
  all_goals exact fun a x z => a _ z (p x)

private theorem pad_axiom (rigid : v.flexible = 0) (w) (ok : Domains f w) (k : OWLAxiom v)
    (inc : ∀ s ∈ k.normalize, ∀ c ∈ s.classes, c ∈ tab) :
    holds f w k → ∀ a ∈ translate tab k, Pointed.holds a (pad f tab) w := by
  have fixed (a : Individual v) : (pick f w).toFun ((f.loc w).name a) = (f.loc w).name a := by
    apply (pick f w).fix
    cases a with
    | inl a => exact ok.2 a
    | inr a => have h : a.val < v.flexible := a.isLt; omega
  cases k <;> simp only [translate,holds,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Pointed.holds,OWLAxiom.trueAt,
    guard_eval,pad_eval,pad_rel,pad_data]
  all_goals first
    | exact id
    | exact fun h s hs a ha u hu => pad_law f tab u (ok.1 u hu) s (inc s hs) (h u hu s hs) a ha
    | simp only [show ∀ a, ((pad f tab).loc w).name a = (f.loc w).name a from fun _ => rfl,fixed]; exact id

theorem pad_model (o : OWLSource v) (rigid : v.flexible = 0) (w) (h : Models o.axioms f w) :
    ∀ a ∈ (compile o).axioms, Pointed.holds a (pad f o.normalize.expressions) w := by
  simp only [compile,List.forall_mem_append,List.forall_mem_flatMap,setup_iff]
  constructor
  · exact ⟨fun u hu => (exists_congr (pad_live f _ u)).mpr (h.1.1 u hu),
      fun a => (pad_live f _ w _).mpr (h.1.2 a)⟩
  · intro k hk
    apply pad_axiom f _ rigid w h.1 k _ (h.2 k hk)
    intro s hs c hc
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨s,List.mem_flatMap.mpr ⟨k,hk,hs⟩,hc⟩))

end Padding

theorem compile_correct (o : OWLSource v) (rigid : v.flexible = 0) (scope)
    (d : DataMap (v.sig m)) :
    Entails o scope d ↔ Pointed.OWLEntails (compile o) scope d := by
  constructor
  · intro h f w ok
    have yes := h f w (restrict_model o f w ok)
    cases scope <;> simpa only [compile,Scope.atWorld,guard_eval] using yes
  · intro h f w ok
    have yes := h (pad f o.normalize.expressions) w (pad_model f o rigid w ok)
    cases scope <;> simpa only [compile,Scope.atWorld,guard_eval,pad_eval] using yes

theorem translation_correct (o : OWLSource v) (rigid : v.flexible = 0) (scope)
    (d : DataMap (v.sig m)) :
    Entails o scope d ↔ ¬∃ f : Frame _ d, (Pointed.translate (compile o) scope).counter f :=
  (compile_correct o rigid scope d).trans (Pointed.translation_correct _ rigid scope d)

section Queries
variable (ks : List (OWLAxiom v)) (d : DataMap (v.sig m))

theorem instance_test (a : Fin v.rigid) (c : Expr v) :
    (∀ (f : Frame _ d) w, Models ks f w → eval f c w ((f.loc w).name (.inl a))) ↔
      Entails ⟨ks,.nom (.inl a),c⟩ .here d := by
  constructor
  · rintro h f w ok _ ⟨_,rfl⟩
    exact h f w ok
  · exact fun h f w ok => h f w ok _ ⟨ok.1.2 a,rfl⟩

theorem necessary_instance (a : Fin v.rigid) (c : Expr v) :
    (∀ (f : Frame _ d) w, Models ks f w → ∀ u, f.acc w u →
      live f u ((f.loc u).name (.inl a)) → eval f c u ((f.loc u).name (.inl a))) ↔
      Entails ⟨ks,.nom (.inl a),c⟩ .necessary d := by
  constructor
  · rintro h f w ok u hu _ ⟨hx,rfl⟩
    exact h f w ok u hu hx
  · exact fun h f w ok u hu hx => h f w ok u hu _ ⟨hx,rfl⟩

/-- A single inclusion of rigid nominals tests identity. The point
supplies an occurrence, and rigidity carries equality even to worlds
where neither nominal has a member. -/
theorem nominal_inclusion (a b : Fin v.rigid) :
    Entails ⟨ks,.nom (.inl a),.nom (.inl b)⟩ .necessary d ↔
      ∀ (f : Frame _ d) w, Models ks f w → ∀ u,
        (f.loc u).name (.inl a) = (f.loc u).name (.inl b) := by
  rw [← necessary_instance]
  constructor
  · intro h f w ok u
    have e := (h f w ok w (f.refl w) (ok.1.2 a)).2
    exact f.inj u ((f.rigid u w a).trans ((congrArg (f.place w) e).trans (f.rigid w u b)))
  · exact fun h f w ok u _ hx => ⟨hx,h f w ok u⟩

theorem object_test (a b : Fin v.rigid) (r : Role) :
    (∀ (f : Frame _ d) w, Models ks f w →
      (f.loc w).rel r ((f.loc w).name (.inl a)) ((f.loc w).name (.inl b))) ↔
      Entails ⟨ks,.nom (.inl a),hasObjectValue r (.inl b)⟩ .here d := by
  rw [←instance_test]
  constructor
  · exact fun h f w ok => ⟨ok.1.2 a,_,h f w ok,ok.1.2 b,rfl⟩
  · intro h f w ok
    obtain ⟨_,_,edge,_,rfl⟩ := h f w ok
    exact edge

theorem data_test (a : Fin v.rigid) (r : DRole) (i : Literal v) :
    (∀ (f : Frame _ d) w, Models ks f w →
      (f.loc w).dataRel r ((f.loc w).name (.inl a)) (d.lit i)) ↔
      Entails ⟨ks,.nom (.inl a),hasDataValue r i⟩ .here d := by
  rw [←instance_test]
  simp only [hasDataValue,eval,liftRange,DR.holds,exists_eq_right]
  exact ⟨fun h f w ok => ⟨ok.1.2 a,h f w ok⟩,fun h f w ok => (h f w ok).2⟩

theorem negative_object_test (a b : Fin v.rigid) (r : Role) :
    (∀ (f : Frame _ d) w, Models ks f w →
      ¬(f.loc w).rel r ((f.loc w).name (.inl a)) ((f.loc w).name (.inl b))) ↔
      Entails ⟨ks,.conj (.nom (.inl a)) (hasObjectValue r (.inl b)),.bot⟩ .here d := by
  constructor
  · rintro h f w ok _ ⟨⟨_,rfl⟩,_,_,edge,_,rfl⟩
    exact h f w ok edge
  · exact fun h f w ok edge => h f w ok _ ⟨⟨ok.1.2 a,rfl⟩,ok.1.2 a,_,edge,ok.1.2 b,rfl⟩

theorem negative_data_test (a : Fin v.rigid) (r : DRole) (i : Literal v) :
    (∀ (f : Frame _ d) w, Models ks f w → ¬(f.loc w).dataRel r ((f.loc w).name (.inl a)) (d.lit i)) ↔
      Entails ⟨ks,.conj (.nom (.inl a)) (hasDataValue r i),.bot⟩ .here d := by
  constructor
  · intro h f w ok x hx
    simp only [eval,hasDataValue,liftRange,DR.holds] at hx
    rcases hx with ⟨⟨_,rfl⟩,_,_,edge,rfl⟩
    exact h f w ok edge
  · exact fun h f w ok edge => h f w ok _ ⟨⟨ok.1.2 a,rfl⟩,ok.1.2 a,_,edge,rfl⟩

theorem satisfiable_test (c : Expr v) :
    (∃ f : Frame _ d, ∃ w, Models ks f w ∧ ∃ x, eval f c w x) ↔
      ¬Entails ⟨ks,c,.bot⟩ .here d := by
  simp [Entails,Scope.atWorld,eval]

theorem consistency_test :
    (∃ f : Frame _ d, ∃ w, Models ks f w) ↔ ¬Entails ⟨ks,.top,.bot⟩ .here d := by
  rw [←satisfiable_test]
  exact ⟨fun ⟨f,w,ok⟩ => ⟨f,w,ok,ok.1.1 w (f.refl w)⟩,fun ⟨f,w,ok,_⟩ => ⟨f,w,ok⟩⟩

end Queries
end ModalEL.Presence
