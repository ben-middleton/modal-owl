import ModalDL.Address

/-!
A modal-free target alphabet. The constructors for fresh predicate names
are disjoint namespaces. The only distinguished individual is the anchor.
Data property 'none' and object role 'bot' are the empty properties.
A nonempty concept is shorthand for a class assertion on an anonymous
witness, or for an existential over the universal role from the anchor.
-/
namespace ModalDL.Target
open DL Address

structure Guard (s : Sig) where
  left : Fin s.names
  right : Fin s.names
  prop : P s
deriving DecidableEq

inductive Atom (s : Sig) (m : Nat)
  | old (i : Nat)
  | label (i : Fin m)
  | centre
  | digit (i : Column s.names m)
  | flag (g : Guard s)
deriving DecidableEq

inductive Letter (s : Sig) (m : Nat)
  | old (r : R s)
  | zone
  | home
  | spoke (a : Person s)
  | step (i : Column s.names m)
  | witness (i : Fin m)
deriving DecidableEq

inductive Op (s : Sig) (m : Nat)
  | fwd (r : Letter s m)
  | rev (r : Letter s m)
  | top | bot
deriving DecidableEq

inductive Field (s : Sig)
  | old (p : Fin s.props)
  | stored (a : Fin s.names) (p : Fin s.props)
  | copy (g : Guard s) (a : Fin s.names) (p : Fin s.props)
  | pool (a : Fin s.names) (t : Test s)
  | part (g : Guard s) (a : Fin s.names) (t : Test s)
deriving DecidableEq

abbrev Data (s : Sig) := Option (Field s)

inductive C (s : Sig) (m : Nat)
  | top | bot | anchor | atom (a : Atom s m)
  | neg (c : C s m)
  | both (c e : C s m)
  | either (c e : C s m)
  | some (r : Op s m) (c : C s m)
  | only (r : Op s m) (c : C s m)
  | ge (k : Nat) (r : Op s m) (c : C s m)
  | self (r : Op s m)
  | data (k : Nat) (p : Data s) (range : Nat)
deriving DecidableEq

inductive Ax (s : Sig) (m : Nat)
  | sub (c e : C s m)
  | nonempty (c : C s m)
  | incl (rs : List (Op s m)) (r : Op s m)
  | apart (r t : Op s m)
  | func (r : Op s m)
  | dsub (p q : Data s)
  | dapart (p q : Data s)
  | drange (p : Data s) (range : Nat)
deriving DecidableEq

abbrev Theory (s : Sig) (m : Nat) := List (Ax s m)

structure Model (s : Sig) (m : Nat) (d : DataMap) where
  Obj : Type
  anchor : Obj
  unary : Atom s m → Obj → Prop
  edge : Letter s m → Obj → Obj → Prop
  field : Field s → Obj → d.Val → Prop

variable {s : Sig} {m : Nat} {d : DataMap}

def Model.rel (l : Model s m d) : Op s m → l.Obj → l.Obj → Prop
  | .fwd r, x, y => l.edge r x y
  | .rev r, x, y => l.edge r y x
  | .top, _, _ => True
  | .bot, _, _ => False

def Model.dat (l : Model s m d) : Data s → l.Obj → d.Val → Prop
  | .some p, x, v => l.field p x v
  | none, _, _ => False

def Model.atC (l : Model s m d) : C s m → l.Obj → Prop
  | .top, _ => True
  | .bot, _ => False
  | .anchor, x => x = l.anchor
  | .atom a, x => l.unary a x
  | .neg c, x => ¬l.atC c x
  | .both c e, x => l.atC c x ∧ l.atC e x
  | .either c e, x => l.atC c x ∨ l.atC e x
  | .some r c, x => ∃ y, l.rel r x y ∧ l.atC c y
  | .only r c, x => ∀ y, l.rel r x y → l.atC c y
  | .ge k r c, x => Count k (fun y => l.rel r x y ∧ l.atC c y)
  | .self r, x => l.rel r x x
  | .data k p t, x => Count k (fun v => l.dat p x v ∧ d.mem t v)

def Model.holds (l : Model s m d) : Ax s m → Prop
  | .sub c e => ∀ x, l.atC c x → l.atC e x
  | .nonempty c => ∃ x, l.atC c x
  | .incl rs r => ∀ x y, walk l.rel rs x y → l.rel r x y
  | .apart r t => ∀ x y, l.rel r x y → l.rel t x y → False
  | .func r => ∀ x y z, l.rel r x y → l.rel r x z → y = z
  | .dsub p q => ∀ x v, l.dat p x v → l.dat q x v
  | .dapart p q => ∀ x v, l.dat p x v → l.dat q x v → False
  | .drange p t => ∀ x v, l.dat p x v → d.mem t v

def Model.sat (l : Model s m d) (t : Theory s m) := ∀ a ∈ t, l.holds a

def Consistent (d : DataMap) (t : Theory s m) := ∃ l : Model s m d, l.sat t

def C.every : List (C s m) → C s m
  | [] => .top
  | c :: cs => .both c (.every cs)
def C.any : List (C s m) → C s m
  | [] => .bot
  | c :: cs => .either c (.any cs)

section Semantics
variable (l : Model s m d)

@[simp] theorem every_iff (cs : List (C s m)) (x) :
    l.atC (.every cs) x ↔ ∀ c ∈ cs, l.atC c x := by
  induction cs <;> simp [C.every,Model.atC, *]

@[simp] theorem any_iff (cs : List (C s m)) (x) :
    l.atC (.any cs) x ↔ ∃ c ∈ cs, l.atC c x := by
  induction cs <;> simp [C.any,Model.atC, *]

theorem every_map {I} (xs : List I) (f : I → C s m) (x) :
    l.atC (.every (xs.map f)) x ↔ ∀ i ∈ xs, l.atC (f i) x := by
  simp only [every_iff,List.forall_mem_map]

theorem any_map {I} (xs : List I) (f : I → C s m) (x) :
    l.atC (.any (xs.map f)) x ↔ ∃ i ∈ xs, l.atC (f i) x :=
  (any_iff ..).trans (Query.any_map ..)

@[simp] theorem sat_nil : l.sat [] := by simp [Model.sat]
@[simp] theorem sat_cons (a : Ax s m) (t : Theory s m) :
    l.sat (a :: t) ↔ l.holds a ∧ l.sat t := by simp [Model.sat]

@[simp] theorem sat_append (a b : Theory s m) :
    l.sat (a ++ b) ↔ l.sat a ∧ l.sat b := by simp only [Model.sat,List.forall_mem_append]

theorem sat_map {I} (xs : List I) (f : I → Ax s m) :
    l.sat (xs.map f) ↔ ∀ i ∈ xs, l.holds (f i) := by simp [Model.sat]

theorem sat_for {I} (xs : List I) (f : I → Theory s m) :
    l.sat (xs.flatMap f) ↔ ∀ i ∈ xs, l.sat (f i) := by
  simp only [Model.sat,List.forall_mem_flatMap]

/-- Two positive inclusions carry a Boolean observation across a role edge. -/
def carry (r : Op s m) (c : C s m) : Theory s m :=
  [.sub c (.only r c),.sub (.neg c) (.only r (.neg c))]

theorem carry_iff (r : Op s m) (c : C s m) :
    l.sat (carry r c) ↔ ∀ x y, l.rel r x y → (l.atC c x ↔ l.atC c y) := by
  simp only [carry,sat_cons,sat_nil,and_true,Model.holds,Model.atC]
  constructor
  · rintro ⟨a,b⟩ x y h
    exact ⟨fun v => a x v y h,fun v => Classical.byContradiction fun w => b x w y h v⟩
  · intro h
    exact ⟨fun x p y e => (h x y e).mp p,fun x p y e z => p ((h x y e).mpr z)⟩

end Semantics

def people (s : Sig) : List (Person s) :=
  (List.finRange s.names).map Sum.inl ++ (List.finRange s.aux).map Sum.inr
@[simp] theorem mem_people (a : Person s) : a ∈ people s := by cases a <;> simp [people]

def props (s : Sig) : List (P s) := none :: (List.finRange s.props).map some
@[simp] theorem mem_props (p : P s) : p ∈ props s := by cases p <;> simp [props]

def guards (s : Sig) : List (Guard s) :=
  (List.finRange s.names).flatMap fun a => (List.finRange s.names).flatMap fun b =>
    (props s).map fun p => ⟨a,b,p⟩

@[simp] theorem mem_guards (g : Guard s) : g ∈ guards s := by
  cases g; simp [guards]

def relabel : Role s → Op s m
  | .fwd r => .fwd (.old r) | .rev r => .rev (.old r)
  | .top => .fwd .zone | .bot => .bot

def main (p : P s) : Data s := p.map Field.old
def stored (a : Fin s.names) (p : P s) : Data s := p.map (Field.stored a)
def shadow (g : Guard s) (a : Fin s.names) (p : P s) : Data s := p.map (Field.copy g a)

end ModalDL.Target
