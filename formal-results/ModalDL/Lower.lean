import ModalDL.DirectProfile

/-!
Ordinary (nonmodal, object-only) concept satisfiability. This is the
source problem for all four lower reductions. There are no keys,
datatypes, auxiliary individuals, or primitive modalities in this syntax.
-/
namespace ModalDL.Lower
open DL Roles

inductive Concept (s : Sig)
  | top
  | atom (i : Nat)
  | nom (i : Fin s.names)
  | neg (c : Concept s)
  | conj (c e : Concept s)
  | ex (r : Role s) (c : Concept s)
  | ge (k : Nat) (r : Role s) (c : Concept s)
  | self (r : Role s)
deriving DecidableEq

structure Model (s : Sig) where
  Obj : Type
  inhabited : Nonempty Obj
  name : Fin s.names → Obj
  atom : Nat → Obj → Prop
  edge : R s → Obj → Obj → Prop

variable {s v : Sig} {d : DataMap}

def Model.holds (l : Model s) : Concept s → l.Obj → Prop
  | .top, _ => True
  | .atom i, x => l.atom i x
  | .nom a, x => x = l.name a
  | .neg c, x => ¬l.holds c x
  | .conj c e, x => l.holds c x ∧ l.holds e x
  | .ex r c, x => ∃ y, r.eval l.edge x y ∧ l.holds c y
  | .ge k r c, x => Count k (fun y => r.eval l.edge x y ∧ l.holds c y)
  | .self r, x => r.eval l.edge x x

def Concept.safe (S : Role s → Prop) : Concept s → Prop
  | .neg c | .ex _ c => c.safe S
  | .conj c e => c.safe S ∧ e.safe S
  | .ge _ r c => S r ∧ c.safe S
  | .self r => S r
  | _ => True

def Concept.units : Concept s → Nat
  | .top | .nom _ | .self _ => 2
  | .atom i => 2 + i.log2
  | .neg c => 1+c.units
  | .conj c e => 1+c.units+e.units
  | .ex _ c => 2+c.units
  | .ge k _ c => 3+k.log2+c.units

theorem Concept.positive (c : Concept s) : 0 < c.units :=
  by cases c <;> simp only [units] <;> omega

def plainRole : Role s → Prop
  | .fwd _ | .rev _ => True
  | .top | .bot => False

/-- Exactly the syntactic property needed to turn off a block.
The hard inputs have no built-in roles in the role inclusions and
all inclusion bodies are nonempty. -/
def ordinaryLaw : RoleLaw s → Prop
  | .incl w a => (∃ r, r ∈ w) ∧ plainRole a ∧ ∀ r ∈ w, plainRole r
  | .apart a b => plainRole a ∧ plainRole b

structure Seed where
  sig : Sig
  roles : List (RoleLaw sig)
  sub : List (Concept sig × Concept sig)
  goal : Concept sig

namespace Seed
variable (t : Seed)

def weight (p : Concept s × Concept s) := p.1.units+p.2.units

def size := t.sig.size + total RoleLaw.units t.roles + total weight t.sub + t.goal.units

structure Solution (l : Model t.sig) : Prop where
  roles : ∀ r ∈ t.roles, r.holds (fun a => a.eval l.edge)
  sub : ∀ p ∈ t.sub, ∀ x, l.holds p.1 x → l.holds p.2 x
  witness : ∃ x, l.holds t.goal x

def positive := ∃ l, t.Solution l

/-- The second regime needs only the case with no role inclusions.
Both regimes allow inverse roles inside class expressions. -/
structure Certificate (S : Role t.sig → Prop) : Prop extends Base t.roles S where
  ordinary : ∀ r ∈ t.roles, ordinaryLaw r
  goal : t.goal.safe S
  sub : ∀ p ∈ t.sub, p.1.safe S ∧ p.2.safe S

def valid := ∃ S, t.Certificate S

end Seed

theorem empty_rel {X : Type} (e : R s → X → X → Prop) (g : ∀ i x y, ¬e i x y)
    {r} (h : plainRole (s:=s) r) (x y) : ¬r.eval e x y := by
  cases r with
  | fwd a => exact g a x y
  | rev a => exact g a y x
  | top | bot => contradiction

theorem off {X : Type} (e : R s → X → X → Prop) (g : ∀ i x y, ¬e i x y)
    {r : RoleLaw s} (h : ordinaryLaw r) : r.holds (fun a => a.eval e) := by
  cases r with
  | apart a b => exact fun x y p => (empty_rel e g h.1 x y p).elim
  | incl w a =>
    cases w with
    | nil =>
      obtain ⟨r,hr⟩ := h.1
      contradiction
    | cons b bs =>
      rintro x y ⟨z,hz,_⟩
      exact (empty_rel e g (h.2.2 b (List.mem_cons_self ..)) x z hz).elim

structure Map (s v : Sig) where
  person : Fin s.names → Fin v.names
  atom : Nat → Nat
  prop : R s → R v

namespace Map
variable (e : Map s v)

def embed : Concept s → Expr v
  | .top => .top
  | .atom a => .atom (e.atom a)
  | .nom a => .nom (.inl (e.person a))
  | .neg c => .neg (embed c)
  | .conj a b => .conj (embed a) (embed b)
  | .ex r c => .ex (rename e.prop r) (embed c)
  | .ge k r c => .ge k (rename e.prop r) (embed c)
  | .self r => .self (rename e.prop r)

def restrict (l : Local v d) : Model s where
  Obj := l.Obj
  inhabited := l.inhabited
  name := fun i => l.rigid (e.person i)
  atom := fun i => l.atom (e.atom i)
  edge := fun i => l.edges (e.prop i)

theorem rel (l : Local v d) (r : Role s) :
    l.rel (rename e.prop r) = r.eval (e.restrict l).edge := by cases r <;> rfl

theorem path (l : Local v d) (w) (x y) :
    walk l.rel (w.map (rename e.prop)) x y ↔
      walk (fun r => r.eval (e.restrict l).edge) w x y := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    simp only [List.map_cons,walk,e.rel,ih] <;> rfl

theorem law (l : Local v d) (r : RoleLaw s) :
    (renameLaw e.prop r).holds l.rel ↔ r.holds (fun a => a.eval (e.restrict l).edge) := by
  cases r <;> simp only [renameLaw,RoleLaw.holds,e.path,e.rel] <;> rfl

theorem truth (f : Frame v d) (w) (c : Concept s) (x) :
    eval f (e.embed c) w x ↔ (e.restrict (f.loc w)).holds c x := by
  induction c generalizing x with
  | ex r a ih => simp only [embed,eval,Model.holds,e.rel,ih] <;> rfl
  | ge k r c ih =>
    simp only [embed,eval,Model.holds,e.rel]
    exact count_congr k (fun y => and_congr Iff.rfl (ih y))
  | self r => simp only [embed,eval,Model.holds,e.rel]
  | neg c ih => exact not_congr (ih x)
  | conj a b ih jh => exact and_congr (ih x) (jh x)
  | _ => rfl

theorem safe {S : Role s → Prop} {T : Role v → Prop}
    (h : ∀ r, T (rename e.prop r) ↔ S r) (c : Concept s) (g : c.safe S) :
    Roles.safe T (e.embed c) := by
  induction c with
  | ge _ r _ ih => exact ⟨(h r).mpr g.1,ih g.2⟩
  | self r => exact (h r).mpr g
  | neg _ ih | ex _ _ ih => exact ih g
  | conj _ _ ih jh => exact ⟨ih g.1,jh g.2⟩
  | _ => trivial

end Map
end ModalDL.Lower
