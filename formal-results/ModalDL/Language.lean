import ModalDL.Core

/-!
Decoded abstract syntax shared by the two reductions. Auxiliary individuals
are existentially bound in their local interpretation. They can coincide
with a rigid name without being counted as additional key participants.
Binary counts are kept as numbers. A data-range index refers to a definition
in the shared datatype map, including Boolean ranges and literal singletons.
-/

namespace ModalDL.DL

structure Sig where
  names : Nat
  aux : Nat
  roles : Nat
  props : Nat

abbrev Person (s : Sig) := Fin s.names ⊕ Fin s.aux
abbrev R (s : Sig) := Fin s.roles
/-- The empty data property is represented by none. The top data property
is eliminated with its tautological superproperty inclusions. -/
abbrev P (s : Sig) := Option (Fin s.props)

structure DataMap where
  Val : Type
  inhabited : Nonempty Val
  mem : Nat → Val → Prop

abbrev Count := @Counterpart.atLeast

theorem count_congr {X : Type} {a b : X → Prop} (k : Nat) (h : ∀ x, a x ↔ b x) :
    Count k a ↔ Count k b := by
  rw [show a = b from funext fun x => propext (h x)]

theorem count_mono {X : Type} {a b : X → Prop} {k : Nat} (h : ∀ x, a x → b x) :
    Count k a → Count k b := by
  rintro ⟨f,hf,inj⟩
  exact ⟨f,fun i => h _ (hf i),inj⟩

theorem count_transport {X Y : Type} {a : X → Prop} {b : Y → Prop} (k : Nat)
    (f : X → Y) (inj : ∀ x y, f x = f y → x = y)
    (agree : ∀ x, a x ↔ b (f x)) (onto : ∀ y, b y → ∃ x, f x = y) :
    Count k a ↔ Count k b := by
  constructor
  · rintro ⟨g,hg,ig⟩
    exact ⟨f ∘ g,fun i => (agree _).mp (hg i),fun i j e => ig i j (inj _ _ e)⟩
  · rintro ⟨g,hg,ig⟩
    let u i := Classical.choose (onto _ (hg i))
    have eu (i) : f (u i) = g i := Classical.choose_spec (onto _ (hg i))
    exact ⟨u,fun i => (agree _).mpr ((eu i).symm ▸ hg i),fun i j e =>
      ig i j ((eu i).symm.trans ((congrArg f e).trans (eu j)))⟩

inductive Role (s : Sig)
  | fwd (r : R s) | rev (r : R s) | top | bot
deriving DecidableEq, Repr

variable {s : Sig} {d : DataMap}

def Role.inv : Role s → Role s
  | .fwd r => .rev r | .rev r => .fwd r | .top => .top | .bot => .bot

def Role.eval {X : Type} (e : R s → X → X → Prop) : Role s → X → X → Prop
  | .fwd r, x, y => e r x y
  | .rev r, x, y => e r y x
  | .top, _, _ => True
  | .bot, _, _ => False

theorem Role.inverse {X : Type} (e : R s → X → X → Prop) (r : Role s) (x y) :
    r.inv.eval e x y ↔ r.eval e y x := by cases r <;> rfl

def walk {X A : Type} (e : A → X → X → Prop) : List A → X → X → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, e r x z ∧ walk e rs z y

inductive RoleLaw (s : Sig)
  | incl (chain : List (Role s)) (head : Role s)
  | apart (r t : Role s)
deriving DecidableEq

def RoleLaw.holds {X : Type} (e : Role s → X → X → Prop) : RoleLaw s → Prop
  | .incl rs r => ∀ x y, walk e rs x y → e r x y
  | .apart r t => ∀ x y, e r x y → e t x y → False

structure Test (s : Sig) where
  prop : P s
  range : Nat
  k : Nat
deriving DecidableEq

abbrev Row (s : Sig) (d : DataMap) := P s → d.Val → Prop

def Test.holds (d : DataMap) (row : Row s d) (t : Test s) : Prop :=
  Count t.k (fun v => row t.prop v ∧ d.mem t.range v)

inductive DataLaw (s : Sig)
  | sub (a b : P s) | apart (a b : P s) | range (a : P s) (t : Nat)
deriving DecidableEq

def DataLaw.holds (d : DataMap) (row : Row s d) : DataLaw s → Prop
  | .sub a b => ∀ v, row a v → row b v
  | .apart a b => ∀ v, row a v → row b v → False
  | .range a t => ∀ v, row a v → d.mem t v

/-- Roles and individual denotations belong to a single world. -/
structure Local (s : Sig) (d : DataMap) where
  Obj : Type
  inhabited : Nonempty Obj
  name : Person s → Obj
  atom : Nat → Obj → Prop
  edges : R s → Obj → Obj → Prop
  row : Obj → Row s d
  bottom : ∀ x v, ¬row x none v

def Local.rel (l : Local s d) (r : Role s) := r.eval l.edges

def Local.rigid (l : Local s d) (a : Fin s.names) := l.name (.inl a)

inductive Modality | dia | box
deriving DecidableEq

/-- Boolean complement, conjunction, existential, qualified minimum and
self suffice for the object constructs. A maximum k is a negated minimum
k+1. The same convention applies to data tests. -/
inductive Term (s : Sig) (A M : Type) where
  | top | atom (i : Nat) | label (i : A) | nom (a : Person s)
  | neg (c : Term s A M) | conj (a b : Term s A M)
  | ex (r : Role s) (c : Term s A M)
  | ge (k : Nat) (r : Role s) (c : Term s A M) | self (r : Role s)
  | data (t : Test s) | modal (m : M) (c : Term s A M)
deriving DecidableEq

abbrev Expr (s : Sig) := Term s Empty Modality
abbrev Plain (s : Sig) (m : Nat) := Term s (Fin m) Empty
variable {A M : Type} {m : Nat}

def Term.bot : Term s A M := .neg .top
def Term.disj (a b : Term s A M) : Term s A M := .neg (.conj (.neg a) (.neg b))
def Term.only (r : Role s) (a : Term s A M) : Term s A M := .neg (.ex r (.neg a))
def Term.le (k : Nat) (r : Role s) (a : Term s A M) : Term s A M := .neg (.ge (k+1) r a)
def Term.eq (k : Nat) (r : Role s) (a : Term s A M) : Term s A M :=
  .conj (.ge k r a) (.le k r a)

def Term.dia (c : Expr s) : Expr s := .modal .dia c
def Term.box (c : Expr s) : Expr s := .modal .box c

structure Marked (s : Sig) (d : DataMap) (m : Nat) where
  loc : Local s d
  bits : loc.Obj → Bits m

def plain (l : Marked s d m) : Plain s m → l.loc.Obj → Prop
  | .top, _ => True
  | .atom i, x => l.loc.atom i x
  | .label i, x => l.bits x i = true
  | .nom a, x => x = l.loc.name a
  | .neg c, x => ¬plain l c x
  | .conj a b, x => plain l a x ∧ plain l b x
  | .ex r c, x => ∃ y, l.loc.rel r x y ∧ plain l c y
  | .ge k r c, x => Count k (fun y => l.loc.rel r x y ∧ plain l c y)
  | .self r, x => l.loc.rel r x x
  | .data t, x => t.holds d (l.loc.row x)
  | .modal u _, _ => nomatch u

structure Key (s : Sig) (C : Type) where
  cls : C
  obj : List (Role s)
  dat : List (P s)

def Key.map {C D : Type} (f : C → D) (k : Key s C) : Key s D :=
  ⟨f k.cls,k.obj,k.dat⟩

/-- Direct semantics with a specified set of named participants. -/
def Key.atSet {C : Type} (l : Local s d) (v : C → l.Obj → Prop)
    (k : Key s C) (named : l.Obj → Prop) : Prop :=
  ∀ x y, named x → named y → v k.cls x → v k.cls y →
  (∀ r ∈ k.obj, ∃ z, named z ∧ l.rel r x z ∧ l.rel r y z) →
  (∀ p ∈ k.dat, ∃ z, l.row x p z ∧ l.row y p z) → x = y

def Key.holds {C : Type} (l : Local s d) (v : C → l.Obj → Prop)
    (k : Key s C) : Prop :=
  ∀ a b, v k.cls (l.rigid a) → v k.cls (l.rigid b) →
  (∀ r ∈ k.obj, ∃ z, l.rel r (l.rigid a) (l.rigid z) ∧ l.rel r (l.rigid b) (l.rigid z)) →
  (∀ p ∈ k.dat, ∃ z, l.row (l.rigid a) p z ∧ l.row (l.rigid b) p z) →
  l.rigid a = l.rigid b

theorem Key.minimize {C} (l : Local s d) (v : C → l.Obj → Prop)
    (ks : List (Key s C)) :
    (∃ named, (∀ a, named (l.rigid a)) ∧ ∀ k ∈ ks, k.atSet l v named) ↔
      ∀ k ∈ ks, k.holds l v := by
  constructor
  · rintro ⟨set,h,f⟩ k hk a b ha hb obj dat
    apply f k hk _ _ (h a) (h b) ha hb _ dat
    intro r hr
    obtain ⟨z,x,y⟩ := obj r hr
    exact ⟨_,h z,x,y⟩
  · intro h
    refine ⟨fun x => ∃ a, x = l.rigid a,fun a => ⟨a,rfl⟩,?_⟩
    rintro k hk x y ⟨a,rfl⟩ ⟨b,rfl⟩ ha hb obj dat
    apply h k hk a b ha hb _ dat
    intro r hr
    obtain ⟨z,⟨i,rfl⟩,x,y⟩ := obj r hr
    exact ⟨i,x,y⟩

/-- Decoded laws, and two lists of existential class requirements.
A fact C(a) is represented by nonemptiness of {a} and C. The second
list is used for failure of a necessary inclusion. -/
structure Task (s : Sig) (C : Type) where
  roles : List (RoleLaw s) := []
  datas : List (DataLaw s) := []
  sub : List (C × C) := []
  keys : List (Key s C) := []
  here : List C := []
  there : List C := []

def Task.map {C D} (f : C → D) (t : Task s C) : Task s D where
  roles := t.roles
  datas := t.datas
  sub := t.sub.map fun p => (f p.1,f p.2)
  keys := t.keys.map (Key.map f)
  here := t.here.map f
  there := t.there.map f

def Task.roots {C} (t : Task s C) : List C :=
  t.here ++ t.there ++ (t.sub.map Prod.fst ++ t.sub.map Prod.snd) ++ t.keys.map Key.cls

structure Laws {C : Type} (t : Task s C) (l : Local s d) (v : C → l.Obj → Prop) : Prop where
  roles : ∀ r ∈ t.roles, r.holds l.rel
  datas : ∀ x, ∀ a ∈ t.datas, a.holds d (l.row x)
  sub : ∀ p ∈ t.sub, ∀ x, v p.1 x → v p.2 x
  keys : ∀ k ∈ t.keys, k.holds l v

def Required {C X : Type} (v : C → X → Prop) (cs : List C) := ∀ c ∈ cs, ∃ x, v c x

abbrev Input (s : Sig) := Task s (Expr s)

structure Frame (s : Sig) (d : DataMap) where
  World : Type
  loc : World → Local s d
  ID : Type
  id : ∀ w, (loc w).Obj → ID
  inj : ∀ w x y, id w x = id w y → x = y
  rigid : ∀ w u a, id w ((loc w).rigid a) = id u ((loc u).rigid a)
  point : World

def eval (f : Frame s d) : Expr s → (w : f.World) → (f.loc w).Obj → Prop
  | .top, _, _ => True
  | .atom i, w, x => (f.loc w).atom i x
  | .label i, _, _ => nomatch i
  | .nom a, w, x => x = (f.loc w).name a
  | .neg c, w, x => ¬eval f c w x
  | .conj a b, w, x => eval f a w x ∧ eval f b w x
  | .ex r c, w, x => ∃ y, (f.loc w).rel r x y ∧ eval f c w y
  | .ge k r c, w, x => Count k (fun y => (f.loc w).rel r x y ∧ eval f c w y)
  | .self r, w, x => (f.loc w).rel r x x
  | .data t, w, x => t.holds d ((f.loc w).row x)
  | .modal .dia c, w, x => ∃ u y, f.id w x = f.id u y ∧ eval f c u y
  | .modal .box c, w, x => ∀ u y, f.id w x = f.id u y → eval f c u y

def view (f : Frame s d) (w : f.World) (c : Expr s) (x) := eval f c w x

def Valid (t : Input s) (f : Frame s d) :=
  (∀ w, Laws t (f.loc w) (view f w)) ∧ Required (view f f.point) t.here

def Holds (t : Input s) (d : DataMap) : Prop :=
  ∃ f : Frame s d, Valid t f ∧ ∃ w, Required (view f w) t.there

def Ordinary (t : Task s (Plain s m)) (d : DataMap) : Prop :=
  ∃ l : Marked s d m, Laws t l.loc (plain l) ∧
    Required (plain l) t.here ∧ Required (plain l) t.there

end ModalDL.DL
