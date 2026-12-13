import ModalDL.Stack.Finite

/-! Nondeterministic machines with finitely many stacks and finite control.
A step sees the top symbol of each stack and can push, pop or retain it.
An input word starts on one distinguished stack. Idle steps are allowed,
so a computation using fewer steps also fits a larger square. -/
namespace ModalDL.Stack

inductive Edit (Γ : Type)
  | keep | pop | push (symbol : Γ)
deriving Inhabited

instance {Γ} [Finite Γ] : Finite (Edit Γ) :=
  ⟨.keep :: .pop :: (Finite.all Γ).map Edit.push,by intro e; cases e <;> simp⟩

def Edit.run {Γ} : Edit Γ → List Γ → List Γ
  | .keep, w => w
  | .pop, w => w.tail
  | .push b, w => b::w

structure Machine where
  Q : Type
  Γ : Type
  I : Type
  finiteQ : Finite Q
  finiteΓ : Finite Γ
  finiteI : Finite I
  input : I
  symbol : Bool → Γ
  begin : Q
  accept : Q → Prop
  rule : Q → (I → Option Γ) → (I → Edit Γ) → Q → Prop

attribute [instance] Machine.finiteQ Machine.finiteΓ Machine.finiteI

namespace Machine
variable (m : Machine)

abbrev Store := m.I → List m.Γ
abbrev Row := m.I → Option m.Γ
abbrev Acts := m.I → Edit m.Γ
abbrev Config := m.Q × m.Store

noncomputable def load (w : List Bool) : m.Store := by
  classical
  exact fun i => if i=m.input then w.map m.symbol else []

def read (s : m.Store) (k : Nat) : m.Row := fun i => (s i)[k]?

def update (s : m.Store) (a : m.Acts) : m.Store := fun i => (a i).run (s i)

def valid (q : m.Q) (h : m.Row) (a : m.Acts) (r : m.Q) :=
  m.rule q h a r ∨ (r=q ∧ a=(fun _ => .keep))

def idle : m.Acts := fun _ => .keep

theorem wait (q h) : m.valid q h m.idle q := .inr ⟨rfl,rfl⟩
@[simp] theorem no_change (s) : m.update s m.idle = s := rfl

noncomputable def history (w : List Bool) (actions : Nat → m.Acts) : Nat → m.Store
  | 0 => m.load w
  | t+1 => m.update (history w actions t) (actions t)

structure Accepts (w : List Bool) (time : Nat) : Prop where
  plan : ∃ (q : Nat → m.Q) (a : Nat → m.Acts),
    q 0=m.begin ∧ m.accept (q time) ∧ ∀ j, j < time →
      m.valid (q j) (m.read (m.history w a j) 0) (a j) (q (j+1))

def transition (u v : m.Config) :=
  ∃ a, m.valid u.1 (m.read u.2 0) a v.1 ∧ v.2=m.update u.2 a

inductive Run : Nat → m.Config → m.Config → Prop where
  | done (x) : Run 0 x x
  | step {x y z t} : m.transition x y → Run t y z → Run (t+1) x z

variable {m}

theorem Run.join {x y z t k} (p : m.Run t x y) (q : m.Run k y z) : m.Run (t+k) x z := by
  induction p with
  | done => simpa using q
  | step h _ ih =>
    rw [Nat.succ_add]; exact .step h (ih q)

theorem Run.pad {x y u v} (p : m.Run u x y) (h : u ≤ v) : m.Run v x y := by
  induction h with
  | refl => exact p
  | step _ ih =>
    exact ih.join (.step ⟨m.idle,m.wait ..,rfl⟩ (.done y))

theorem Run.list {x y t} (p : m.Run t x y) :
    ∃ (s : Nat → m.Config) (a : Nat → m.Acts), s 0=x ∧ s t=y ∧
      ∀ i, i<t → m.valid (s i).1 (m.read (s i).2 0) (a i) (s (i+1)).1 ∧
        (s (i+1)).2=m.update (s i).2 (a i) := by
  induction p with
  | done x => exact ⟨fun _ => x,fun _ => m.idle,rfl,rfl,by intro i h; omega⟩
  | @step x y z t e _ ih =>
    obtain ⟨u,v,w⟩ := e
    obtain ⟨s,a,h,k,l⟩ := ih
    refine ⟨fun | 0 => x | i+1 => s i,fun | 0 => u | i+1 => a i,rfl,k,?_⟩
    rintro (_|i) hi
    · simpa only [h] using (show m.valid x.1 (m.read x.2 0) u y.1 ∧
        y.2=m.update x.2 u from ⟨v,w⟩)
    · exact l i (by omega)

theorem accepts_iff (m : Machine) (w k) :
    m.Accepts w k ↔ ∃ y, m.Run k (m.begin,m.load w) y ∧ m.accept y.1 := by
  constructor
  · rintro ⟨q,a,h,f,l⟩
    have e (i) (u : i ≤ k) :
        m.Run i (m.begin,m.load w) (q i,m.history w a i) := by
      induction i with
      | zero => rw [h]; exact .done _
      | succ i ih => exact (ih (by omega)).join (.step ⟨a i,l i u,rfl⟩ (.done _))
    exact ⟨_,e k (Nat.le_refl _),f⟩
  · rintro ⟨y,p,h⟩
    obtain ⟨s,a,b,c,r⟩ := p.list
    have e (i) (u : i ≤ k) : m.history w a i = (s i).2 := by
      induction i with
      | zero => rw [b]; rfl
      | succ i ih =>
        rw [history,ih (by omega)]
        exact (r i u).2.symm
    refine ⟨fun i => (s i).1,a,congrArg Prod.fst b,by simpa only [c] using h,?_⟩
    intro i l
    rw [e i (by omega)]
    exact (r i l).1

theorem Accepts.mono {u v w} (h : m.Accepts w u) (k : u ≤ v) : m.Accepts w v := by
  obtain ⟨y,p,q⟩ := (accepts_iff ..).mp h
  exact (accepts_iff ..).mpr ⟨y,p.pad k,q⟩

end Machine
end ModalDL.Stack
