import ModalDL.Profile

/-! Decoded OWL class expressions. A directory supplies the denotations
of the imported unary data ranges and literal values. Several literal
identifiers can denote the same value. The generated range indices
for complements and singletons are interpreted in that same directory. -/
namespace ModalDL.OWL
open DL

structure Directory extends DataMap where
  literal : Nat → Val

inductive Range
  | all | pos (i : Nat) | outside (i : Nat) | point (i : Nat)
deriving DecidableEq

namespace Range

def index : Range → Nat
  | .all => 0
  | .pos i => 3*i+1
  | .outside i => 3*i+2
  | .point i => 3*i+3

def read : Nat → Range
  | 0 => .all
  | i+1 => if i % 3 = 0 then .pos (i/3)
           else if i % 3 = 1 then .outside (i/3) else .point (i/3)

theorem read_index (r : Range) : read r.index = r := by
  cases r <;> simp only [index,read] <;> (repeat' split) <;> simp only [pos.injEq,outside.injEq,point.injEq,reduceCtorEq] <;> omega

def accepts (d : Directory) : Range → d.Val → Prop
  | .all, _ => True
  | .pos i, v => d.mem i v
  | .outside i, v => ¬d.mem i v
  | .point i, v => v = d.literal i

end Range

def Directory.map (d : Directory) : DataMap :=
  {d.toDataMap with mem := fun i => Range.accepts d (Range.read i)}

@[simp] theorem Directory.atIndex (d : Directory) (r : Range) (v) :
    d.map.mem r.index v ↔ r.accepts d v := by
  change (Range.read r.index).accepts d v ↔ _
  rw [Range.read_index]

inductive Comparison | minimum | maximum | exact
deriving DecidableEq

def Comparison.holds {X : Type} (j : Comparison) (k : Nat) (p : X → Prop) :=
  match j with
  | .minimum => Count k p
  | .maximum => ¬Count (k+1) p
  | .exact => Count k p ∧ ¬Count (k+1) p

theorem Comparison.congr {X : Type} (j : Comparison) (k : Nat) {p q : X → Prop}
    (h : ∀ x, p x ↔ q x) : j.holds k p ↔ j.holds k q := by
  rw [show p = q from funext fun x => propext (h x)]

/-- Intersection and union use binary association. A nominal list
also covers the empty and singleton cases. -/
inductive Concept (s : Sig)
  | top | bot | atom (i : Nat)
  | oneOf (as : List (Person s))
  | neg (c : Concept s)
  | both (c e : Concept s)
  | either (c e : Concept s)
  | some (r : Role s) (c : Concept s)
  | only (r : Role s) (c : Concept s)
  | value (r : Role s) (a : Person s)
  | self (r : Role s)
  | card (op : Comparison) (k : Nat) (r : Role s) (c : Concept s)
  | dataSome (p : P s) (r : Nat)
  | dataOnly (p : P s) (r : Nat)
  | dataValue (p : P s) (i : Nat)
  | dataCard (op : Comparison) (k : Nat) (p : P s) (r : Range)
  | possible (c : Concept s)
  | necessary (c : Concept s)
deriving DecidableEq

variable {s : Sig} {d : Directory}

def truth (d : Directory) (f : Frame s d.map) :
    Concept s → (w : f.World) → (f.loc w).Obj → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .atom i, w, x => (f.loc w).atom i x
  | .oneOf l, w, x => ∃ a ∈ l, x = (f.loc w).name a
  | .neg c, w, x => ¬truth d f c w x
  | .both c e, w, x => truth d f c w x ∧ truth d f e w x
  | .either c e, w, x => truth d f c w x ∨ truth d f e w x
  | .some r c, w, x => ∃ y, (f.loc w).rel r x y ∧ truth d f c w y
  | .only r c, w, x => ∀ y, (f.loc w).rel r x y → truth d f c w y
  | .value r a, w, x => (f.loc w).rel r x ((f.loc w).name a)
  | .self r, w, x => (f.loc w).rel r x x
  | .card op k r c, w, x => op.holds k (fun y => (f.loc w).rel r x y ∧ truth d f c w y)
  | .dataSome p r, w, x => ∃ v, (f.loc w).row x p v ∧ d.mem r v
  | .dataOnly p r, w, x => ∀ v, (f.loc w).row x p v → d.mem r v
  | .dataValue p i, w, x => (f.loc w).row x p (d.literal i)
  | .dataCard op k p r, w, x => op.holds k (fun v => (f.loc w).row x p v ∧ r.accepts d v)
  | .possible c, w, x => ∃ u y, f.id w x = f.id u y ∧ truth d f c u y
  | .necessary c, w, x => ∀ u y, f.id w x = f.id u y → truth d f c u y

namespace Concept

def all : List (Concept s) → Concept s
  | [] => .top
  | c::cs => .both c (all cs)

def any : List (Concept s) → Concept s
  | [] => .bot
  | c::cs => .either c (any cs)

theorem all_iff (f : Frame s d.map) (cs : List (Concept s)) (w x) :
    truth d f (all cs) w x ↔ ∀ c ∈ cs, truth d f c w x := by
  induction cs <;> simp [all,truth, *]

theorem any_iff (f : Frame s d.map) (cs : List (Concept s)) (w x) :
    truth d f (any cs) w x ↔ ∃ c ∈ cs, truth d f c w x := by
  induction cs <;> simp [any,truth, *]

def children : Concept s → List (Concept s)
  | .neg c | .some _ c | .only _ c | .card _ _ _ c | .possible c | .necessary c => [c]
  | .both a b | .either a b => [a,b]
  | _ => []

def parts : Concept s → List (Concept s)
  | a@(.neg c) | a@(.some _ c) | a@(.only _ c) | a@(.card _ _ _ c)
  | a@(.possible c) | a@(.necessary c) => a :: parts c
  | a@(.both c e) | a@(.either c e) => a :: (parts c ++ parts e)
  | a => [a]

theorem parts_eq (c : Concept s) : c.parts = c :: c.children.flatMap parts := by
  cases c <;> simp [parts,children]

end Concept
end ModalDL.OWL
