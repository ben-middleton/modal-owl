import ModalDL.Circuit.Driver

/-! Deterministic finite control with a fixed finite family of stacks.
The machine starts with the raw prefix word on its data stack. After
halting that same stack gives the output, with auxiliary symbols erased
by a fixed per-symbol map. A halted configuration stays unchanged. -/
namespace ModalDL.Transducer
open Stack Time Circuit

structure Device where
  Q : Type
  Γ : Type
  I : Type
  finiteQ : Finite Q
  finiteΓ : Finite Γ
  finiteI : Finite I
  data : I
  symbol : Bool → Γ
  display : Γ → Option Bool
  begin : Q
  step : Q → (I → Option Γ) → Option (Q × (I → Edit Γ))

attribute [instance] Device.finiteQ Device.finiteΓ Device.finiteI

namespace Device
variable (m : Device)

abbrev Store := m.I → List m.Γ
abbrev Config := m.Q × m.Store
abbrev View := m.Q × (m.I → Option m.Γ)

noncomputable def initial (x : D) : m.Config := by
  classical
  exact (m.begin,fun i => if i=m.data then x.word.map m.symbol else [])

def view (z : m.Config) : m.View := (z.1,fun i => (z.2 i).head?)
def call (v : m.View) := m.step v.1 v.2
def advance (z : m.Config) : m.Config :=
  match m.call (m.view z) with
  | none => z
  | some (q,a) => (q,fun i => (a i).run (z.2 i))
def halt (z : m.Config) := m.call (m.view z)=none
def output (z : m.Config) : Word := (z.2 m.data).flatMap (fun y => (m.display y).toList)

def run (z : m.Config) : Nat → m.Config
  | 0 => z
  | n+1 => m.advance (run z n)

theorem wait {z : m.Config} (h : m.halt z) : m.advance z=z := by
  rw [advance,h]

theorem pad {z} {n k} (h : m.halt (m.run z n)) (e : n≤k) :
    m.run z k=m.run z n := by
  induction e with
  | refl => rfl
  | step _ ih => rw [run,ih,m.wait h]

theorem first (z : m.Config) (n : Nat) :
    m.run z (n+1) = m.run (m.advance z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

end Device

def PolyTime (f : D → D) :=
  ∃ (m : Device) (p : Nat → Nat), Polynomial p ∧
    ∀ x, let z := m.run (m.initial x) (p x.mass)
         m.halt z ∧ m.output z=(f x).word

def byProgram (f : D → D) := ∃ p : Prog, ∀ x, p.run x=f x

def device (c : Controller) : Device where
  Q := Option c.Q
  Γ := Sym
  I := Option Bool
  finiteQ := inferInstance
  finiteΓ := inferInstance
  finiteI := inferInstance
  data := none
  symbol := some
  display := id
  begin := some c.begin
  step
    | none,_ => none
    | some q,h =>
      let r := c.step q (triple h)
      some (r.2,expand r.1)

def config (c : Controller) (q : Option c.Q) (s : Tapes) : (device c).Config :=
  (q,expand s)

theorem controller {c : Controller} {q r s t n} (h : c.Path q s n r t) :
    (device c).run (config c q s) n=config c r t := by
  induction h with
  | refl => rfl
  | @next q s a r u n z e _ ih =>
    rw [Device.first]
    have v : (device c).call ((device c).view (config c (some q) s))=some (r,expand a) := by
      change some ((c.step q (read s)).2, expand (c.step q (read s)).1)=_
      rw [e]
    rw [Device.advance,v]
    have y : (fun i => (expand a i).run (expand s i)) = expand (edit s a) := by
      funext i
      cases i with
      | none => rfl
      | some i => cases i <;> rfl
    change (device c).run (r,fun i => (expand a i).run (expand s i)) n = _
    exact (congrArg (fun v => (device c).run (r,v) n) y).trans ih

theorem initial (c : Controller) (x : D) :
    (device c).initial x = config c (some c.begin) (Engine.raw x.word) := by
  refine Prod.ext rfl ?_
  funext i
  change Option Bool at i
  cases i with
  | none => simp [Device.initial,device,Engine.raw,expand,config]
  | some b => cases b <;> simp [Device.initial,device,Engine.raw,expand,config]

theorem display (c : Controller) (w : Word) :
    (device c).output (config c none (Circuit.pack w [],[],[]))=w := by
  change (Circuit.pack w []).flatMap (fun y => y.toList)=w
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

theorem implement {f : D → D} (h : byProgram f) : PolyTime f := by
  obtain ⟨p,e⟩ := h
  obtain ⟨c,q,g,u⟩ := program p
  let r := Circuit.initial.seq c
  refine ⟨device r,_,cost_poly g,fun x => ?_⟩
  obtain ⟨n,l,t⟩ := u x
  have w := controller ((initial_run x.word).thenDo (t [] [] []))
  have b : 4*x.word.length+6+n ≤ cost q x.mass := by
    have := x.word_size
    have := g.mono x.word_size
    unfold cost; omega
  have a : (device r).halt ((device r).run (config r (some r.begin) (Engine.raw x.word))
      (4*x.word.length+6+n)) := by
    rw [show r=Circuit.initial.seq c from rfl,w]; rfl
  dsimp only
  rw [initial,Device.pad _ a b]
  refine ⟨a,?_⟩
  rw [show r=Circuit.initial.seq c from rfl,w,display]
  exact congrArg D.word (e _)

end ModalDL.Transducer
