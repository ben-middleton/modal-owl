import ModalDL.Grid.Paths

/-! A finite set of rule templates for both reductions. All long path
tests occur positively on the right. The compiler can consequently
overapproximate a path by a role satisfying inclusions. -/
namespace ModalDL.Grid

inductive Mark
  | start | finish | sink | origin
  | west | blank | input (b : Bool)
  | digit (d : Bool) | carryIn (d : Bool)
  | tile (n : Nat) | index (i : Nat)
deriving DecidableEq

inductive F
  | top | corner | atom (p : Mark)
  | neg (p : F) | both (p q : F)
  | some (s : Step) (p : F)
  | unique (s : Step)

inductive Route
  | here | far | shift (d : Bool)

structure Rule where
  pre : F
  kind : Route
  post : F

structure Site where
  X : Type
  anchor : X
  edge : Step → Rel X
  label : Mark → X → Prop

namespace Site
variable (g : Site)

def truth : F → g.X → Prop
  | .top, _ => True
  | .corner, x => x = g.anchor
  | .atom p, x => g.label p x
  | .neg p, x => ¬truth p x
  | .both p q, x => truth p x ∧ truth q x
  | .some s p, x => ∃ y, g.edge s x y ∧ truth p y
  | .unique s, x => ∀ y z, g.edge s y x → g.edge s z x → y = z

def thru (a : Nat) : Route → Rel g.X
  | .here => Eq
  | .far => Line (g.edge none) a
  | .shift d => Across (g.edge none) (g.edge (some d)) a

def meets (a : Nat) (r : Rule) :=
  ∀ x, g.truth r.pre x → ∀ y, g.thru a r.kind x y → g.truth r.post y

def accepts (a : Nat) (rs : List Rule) := ∀ r ∈ rs, g.meets a r

end Site

namespace F
def only (s : Step) (p : F) := neg (some s (neg p))
def is (p : F) (b : Bool) := if b then p else neg p
def different (p q : F) := neg (both (neg (both p (neg q))) (neg (both (neg p) q)))
def paints : List Nat → F
  | [] => neg top
  | c::cs => neg (both (neg (atom (.tile c))) (neg (paints cs)))
def high (d : Bool) := both (atom (.digit d)) (atom (.carryIn d))
def goal := both (atom .start) (atom .origin)

variable (g : Site) (x : g.X)
@[simp] theorem only_iff (s p) :
    g.truth (only s p) x ↔ ∀ y, g.edge s x y → g.truth p y := by
  simp [only,Site.truth]

@[simp] theorem is_iff (p b) : g.truth (is p b) x ↔ (g.truth p x ↔ b=true) := by
  cases b <;> simp [is,Site.truth]

@[simp] theorem different_iff (p q) :
    g.truth (different p q) x ↔ flip (g.truth p x) (g.truth q x) := by
  simp only [different,Site.truth,flip]
  apply Classical.byCases (p:=g.truth p x) <;> intro h <;> simp [h]

@[simp] theorem paints_iff (cs) :
    g.truth (paints cs) x ↔ ∃ c ∈ cs, g.label (.tile c) x := by
  induction cs with
  | nil => simp [paints,Site.truth]
  | cons c cs ih =>
    simp only [paints,Site.truth,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    by_cases h : g.label (.tile c) x <;> simp [h]

end F

def now (p q : F) : Rule := ⟨p,.here,q⟩
def far (p q : F) : Rule := ⟨p,.far,q⟩
def send (p : F) (d : Bool) (q : F) : Rule := ⟨p,.shift d,q⟩

@[simp] theorem now_iff (g : Site) (a p q) :
    g.meets a (now p q) ↔ ∀ x, g.truth p x → g.truth q x := by
  simp [Site.meets,now,Site.thru]

@[simp] theorem far_iff (g : Site) (a p q) :
    g.meets a (far p q) ↔ ∀ x, g.truth p x →
      ∀ y, Line (g.edge none) a x y → g.truth q y := Iff.rfl

@[simp] theorem send_iff (g : Site) (a p d q) :
    g.meets a (send p d q) ↔ ∀ x, g.truth p x →
      ∀ y, Across (g.edge none) (g.edge (some d)) a x y → g.truth q y := Iff.rfl

theorem nil_iff (g : Site) (a) : (∀ r ∈ ([] : List Rule), g.meets a r) ↔ True := by simp

def F.live (q : F) := F.neg (.both (.neg (.atom .sink)) (.neg q))

theorem F.live_iff (g : Site) (y : g.X) (q) :
    g.truth (live q) y ↔ (¬g.label .sink y → g.truth q y) := by
  simp [live,Site.truth]

def copies (p : F) (s : Step) (q : F) : List Rule :=
  [now p (.only s q.live),now (.neg p) (.only s (F.neg q).live)]

@[simp] theorem copies_iff (g : Site) (a p s q) :
    g.accepts a (copies p s q) ↔ ∀ x y, g.edge s x y → ¬g.label .sink y → (g.truth q y ↔ g.truth p x) := by
  simp only [Site.accepts,copies,List.forall_mem_singleton,List.forall_mem_cons,nil_iff,and_true,now_iff,F.only_iff,F.live_iff,Site.truth]
  constructor
  · rintro ⟨h,k⟩ x y e u
    exact ⟨fun l => Classical.byContradiction fun m => k x m y e u l,fun l => h x l y e u⟩
  · intro h
    exact ⟨fun x l y e u => (h x y e u).mpr l,fun x l y e u v => l ((h x y e u).mp v)⟩

def transmits (p : F) (d : Bool) (q : F) :=
  [send p d q,send (.neg p) d (.neg q)]

@[simp] theorem transmits_iff (g : Site) (a p d q) :
    g.accepts a (transmits p d q) ↔ ∀ x y, Across (g.edge none) (g.edge (some d)) a x y →
      (g.truth q y ↔ g.truth p x) := by
  simp only [Site.accepts,transmits,List.forall_mem_singleton,List.forall_mem_cons,nil_iff,and_true,send_iff,Site.truth]
  constructor
  · rintro ⟨h,k⟩ x y e
    exact ⟨fun l => Classical.byContradiction fun m => k x m y e l,fun l => h x l y e⟩
  · intro h
    exact ⟨fun x l y e => (h x y e).mpr l,fun x l y e v => l ((h x y e).mp v)⟩

@[simp] theorem accepts_append (g : Site) (a rs ss) :
    g.accepts a (rs++ss) ↔ g.accepts a rs ∧ g.accepts a ss := by
  simp only [Site.accepts,List.forall_mem_append]

end ModalDL.Grid
