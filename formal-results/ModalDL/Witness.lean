import ModalDL.Laws

/-! Global agreement on rigid objects and local realization of every
true possibility bit. A witness edge need not be an equivalence relation.
The edges certify support, from which the S5 cluster is constructed. -/
namespace ModalDL.Target
open DL
variable {s : Sig} {m : Nat} {d : DataMap}

def globalAt (a : Fin s.names) (c : C s m) : Ax s m :=
  .sub (.both (tag (.inl a)) c) (.only .top (.either (.neg (tag (.inl a))) c))

def uniform (s : Sig) (m : Nat) : Theory s m :=
  (List.finRange s.names).flatMap fun a =>
    (List.finRange s.names).map (fun b => globalAt a (tag (.inl b))) ++
    (List.finRange m).map (fun i => globalAt a (flag i))

def demand (t : Flat s m) (i : Fin m) : Theory s m :=
  let e := Op.fwd (Letter.witness (s:=s) i)
  [.sub (flag i) (.some e (translate (t.body i)))] ++
  (List.finRange s.names).flatMap (fun a => carry e (tag (.inl a))) ++
  (List.finRange m).flatMap (fun j => carry e (flag j))

def demands (t : Flat s m) : Theory s m := (List.finRange m).flatMap (demand t)

def Agree (l : Model s m d) (x y : l.Obj) :=
  (∀ b, l.atC (tag (.inl b)) x ↔ l.atC (tag (.inl b)) y) ∧ l.bits x = l.bits y

def Uniform (l : Model s m d) :=
  ∀ a x y, l.atC (tag (.inl a)) x → l.atC (tag (.inl a)) y → Agree l x y

structure Reaches (t : Flat s m) (l : Model s m d) : Prop where
  step : ∀ x i, l.bits x i = true →
    ∃ y, l.edge (.witness i) x y ∧ l.atC (translate (t.body i)) y
  move : ∀ i x y, l.edge (.witness i) x y → Agree l x y

variable {l : Model s m d} {t : Flat s m}

theorem global_iff (a) (c) : l.holds (globalAt a c) ↔
    ∀ x y, l.atC (tag (.inl a)) x → l.atC (tag (.inl a)) y → (l.atC c x ↔ l.atC c y) := by
  constructor
  · intro f x y hx hy
    exact ⟨fun z => Or.resolve_left (f x ⟨hx,z⟩ y trivial) (fun w => w hy),
      fun z => Or.resolve_left (f y ⟨hy,z⟩ x trivial) (fun w => w hx)⟩
  · intro f x hx y _
    by_cases g : l.atC (tag (.inl a)) y
    · exact Or.inr ((f x y hx.1 g).mp hx.2)
    · exact Or.inl g

theorem bits_eq (x y : l.Obj) :
    l.bits x = l.bits y ↔ ∀ j, l.atC (flag j) x ↔ l.atC (flag j) y := by
  simp only [← bit_true]
  exact ⟨fun h i => by rw [h],fun f => funext fun i => Bool.eq_iff_iff.mpr (f i)⟩

theorem uniform_iff (l : Model s m d) : l.sat (uniform s m) ↔ Uniform l := by
  simp only [uniform,sat_for,sat_append,sat_map,fin_mem,forall_const,global_iff,
    Uniform,Agree,bits_eq]
  exact ⟨fun f a x y u v => ⟨fun b => (f a).1 b x y u v,fun i => (f a).2 i x y u v⟩,
    fun f a => ⟨fun b x y u v => (f a x y u v).1 b,fun i x y u v => (f a x y u v).2 i⟩⟩

theorem reach_iff (l : Model s m d) (t : Flat s m) :
    l.sat (demands t) ↔ Reaches t l := by
  simp only [demands,demand,sat_for,sat_cons,sat_nil,sat_append,fin_mem,
    forall_const,and_true,carry_iff,Model.holds,Model.atC,Model.rel]
  constructor
  · intro f
    exact ⟨fun x i hi => (f i).1.1 x ((bit_true ..).mp hi),
      fun i x y e => ⟨fun a => (f i).1.2 a x y e,(bits_eq ..).mpr (fun j => (f i).2 j x y e)⟩⟩
  · intro h i
    exact ⟨⟨fun x p => h.step x i ((bit_true ..).mpr p),
      fun a x y e => (h.move i x y e).1 a⟩,
      fun j x y e => (bits_eq ..).mp (h.move i x y e).2 j⟩

/-- This redundant direction lets both orientations of 'zone' be treated
as a single letter in the role hierarchy. -/
def symmetric : Ax s m := .incl [.rev .zone] (.fwd .zone)

theorem Layout.symmetry (h : Layout l) : l.holds symmetric := by
  rintro x y ⟨z,g,eq⟩
  change z = y at eq
  subst z
  exact (h.zone_iff x y).mpr ((h.zone_iff ..).mp g).symm

def pack (t : Flat s m) : Theory s m :=
  layout s m ++ dataRules t ++ keyRules t ++ t.task.roles.map roleRule ++ subRules t ++
  uniform s m ++ demands t ++ [wanted t.task.here,wanted t.task.there,symmetric]

structure Packed (t : Flat s m) (l : Model s m d) : Prop where
  layout : Layout l
  data : DataOK t l
  keys : l.sat (keyRules t)
  roles : ∀ r ∈ t.task.roles, ∀ w, On l w r
  sub : ∀ x, AtPoint t l x
  uniform : Uniform l
  reach : Reaches t l
  here : ∃ w, Present l w t.task.here
  there : ∃ w, Present l w t.task.there

theorem pack_iff (t : Flat s m) (l : Model s m d) : l.sat (pack t) ↔ Packed t l := by
  simp only [pack,sat_append,sat_cons,sat_nil,and_true,layout_iff,data_iff,
    sat_map,sub_iff,uniform_iff,reach_iff,wanted_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,r⟩,z⟩,u⟩,v⟩,p,q,_⟩
    exact ⟨a,b,c,fun i hi => (roles_iff a i).mp (r i hi),z,u,v,p,q⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.layout,h.data⟩,h.keys⟩,fun i hi =>
      (roles_iff h.layout i).mpr (h.roles i hi)⟩,h.sub⟩,h.uniform⟩,h.reach⟩,h.here,h.there,h.layout.symmetry⟩

def Similar (a b : Marked s d m) (x : a.loc.Obj) (y : b.loc.Obj) :=
  (∀ z, x = a.loc.rigid z ↔ y = b.loc.rigid z) ∧ a.bits x = b.bits y

theorem Slice.agree {w v : Center l} {a b : Marked s d m}
    (e : Slice t l w a) (f : Slice t l v b) (h : Layout l) (x y) :
    Agree l (e.put x) (f.put y) ↔ Similar a b x y := by
  simp only [Agree,Similar,e.name_iff h,f.name_iff h,e.labels,f.labels,Local.rigid]

end ModalDL.Target
