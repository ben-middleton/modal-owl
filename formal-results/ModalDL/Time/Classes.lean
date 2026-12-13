import ModalDL.Time.Gates

/-! Resource classes and reductions. A nondeterministic computation
is a certificate checked in deterministic polynomial time in the
combined input and certificate length. Soundness is required also for
overlong certificates. Input promises include well-formedness. -/
namespace ModalDL.Time

inductive Level | single | double
deriving DecidableEq

def Level.tower : Level → Nat → Nat
  | .single, n => 2^n
  | .double, n => 2^(2^n)

theorem Level.mono (l : Level) {n m} (h : n ≤ m) : l.tower n ≤ l.tower m := by
  have exp {a b : Nat} := fun g : a ≤ b => Nat.pow_le_pow_right (by decide : 2>0) g
  cases l with
  | single => exact exp h
  | double => exact exp (exp h)

structure Decision where
  Input : Type u
  code : Input → D
  legal : Input → Prop
  yes : Input → Prop

namespace Decision
variable {P : Decision.{u}} {Q : Decision.{v}} {R : Decision.{w}} {l : Level}

def language (p : D → Prop) : Decision := ⟨D,id,fun _ => True,p⟩

def complement (P : Decision) : Decision := {P with yes := fun x => ¬P.yes x}

def restrict (P : Decision) (g : P.Input → Prop) : Decision :=
  {P with legal := fun x => P.legal x ∧ g x}

/-- Polynomial many-one reduction with a deterministic program on
encodings. Neither promises nor semantic answers are given to it. -/
def Reduces (P Q : Decision) :=
  ∃ f : Prog, ∀ x, P.legal x → ∃ y, Q.legal y ∧
    f.run (P.code x) = Q.code y ∧ (P.yes x ↔ Q.yes y)

theorem Reduces.refl (P : Decision) : P.Reduces P :=
  ⟨.copy,fun x h => ⟨x,h,rfl,Iff.rfl⟩⟩

theorem Reduces.trans (p : P.Reduces Q) (q : Q.Reduces R) : P.Reduces R := by
  obtain ⟨f,h⟩ := p
  obtain ⟨g,k⟩ := q
  refine ⟨.after g f,?_⟩
  intro x hx
  obtain ⟨y,hy,e,a⟩ := h x hx
  obtain ⟨z,hz,r,b⟩ := k y hy
  exact ⟨z,hz,by rw [Prog.run_after,e,r],a.trans b⟩

theorem Reduces.negate (p : P.Reduces Q) : P.complement.Reduces Q.complement := by
  obtain ⟨f,h⟩ := p
  refine ⟨f,?_⟩
  intro x hx
  obtain ⟨y,hy,e,a⟩ := h x hx
  exact ⟨y,hy,e,not_congr a⟩

theorem Reduces.cost (h : P.Reduces Q) :
    ∃ f : Prog, ∃ p, Polynomial p ∧ ∀ x, P.legal x → ∃ y, Q.legal y ∧
      f.run (P.code x) = Q.code y ∧ (P.yes x ↔ Q.yes y) ∧
      f.time (P.code x) ≤ p (P.code x).mass ∧ (Q.code y).mass ≤ p (P.code x).mass := by
  obtain ⟨f,g⟩ := h
  refine ⟨f,_,f.poly,?_⟩
  intro x hx
  obtain ⟨y,hy,e,a⟩ := g x hx
  exact ⟨y,hy,e,a,(f.bounded _).2,by rw [← e]; exact (f.bounded _).1⟩

def Verifies (v : Prog) (p : Nat → Nat) (l : Level) (P : Decision) :=
  ∀ x, P.legal x →
    (∀ c, v.run (.pair (P.code x) c) = .num 1 → P.yes x) ∧
    (P.yes x → ∃ c, D.mass c ≤ l.tower (p (P.code x).mass) ∧
      v.run (.pair (P.code x) c) = .num 1)

def Member (l : Level) (P : Decision) :=
  ∃ v p, Polynomial p ∧ Verifies v p l P

def Hard (l : Level) (P : Decision) :=
  ∀ L : D → Prop, Member l (language L) → (language L).Reduces P

def Complete (l : Level) (P : Decision) := Member l P ∧ Hard l P

def CoMember (l : Level) (P : Decision) := Member l P.complement

def CoHard (l : Level) (P : Decision) :=
  ∀ L : D → Prop, CoMember l (language L) → (language L).Reduces P

def CoComplete (l : Level) (P : Decision) := CoMember l P ∧ CoHard l P

theorem Member.pull (g : Member l Q) (e : P.Reduces Q) : Member l P := by
  obtain ⟨v,p,h,t⟩ := g
  obtain ⟨f,hf⟩ := e
  refine ⟨.after v (.both (.after f Prog.copy.left) Prog.copy.right),_,h.comp f.poly,?_⟩
  intro x hx
  obtain ⟨y,hy,eq,iff⟩ := hf x hx
  obtain ⟨sound,full⟩ := t y hy
  constructor
  · intro c hc
    change v.run (.pair (f.run (P.code x)) c) = _ at hc
    rw [eq] at hc
    exact iff.mpr (sound c hc)
  · intro a
    obtain ⟨c,k,b⟩ := full (iff.mp a)
    have z := (f.bounded (P.code x)).1
    rw [eq] at z
    refine ⟨c,Nat.le_trans k (l.mono (h.mono z)),?_⟩
    change v.run (.pair (f.run (P.code x)) c) = _
    rw [eq,b]

theorem Hard.push (g : Hard l P) (e : P.Reduces Q) : Hard l Q :=
  fun _ h => (g _ h).trans e

theorem co_iff : CoComplete l P ↔ Complete l P.complement := by
  refine and_congr Iff.rfl ?_
  constructor
  · intro g L h
    have p : CoMember l (language (fun x => ¬L x)) := by
      simpa [CoMember,language,complement] using h
    obtain ⟨f,a⟩ := g _ p
    refine ⟨f,?_⟩
    intro x hx
    obtain ⟨y,hy,k,iff⟩ := a x hx
    exact ⟨y,hy,k,by simpa [language,complement] using not_congr iff⟩
  · intro g L h
    obtain ⟨f,a⟩ := g (fun x => ¬L x) h
    refine ⟨f,?_⟩
    intro x hx
    obtain ⟨y,hy,k,iff⟩ := a x hx
    exact ⟨y,hy,k,by simpa [language,complement] using not_congr iff⟩

end Decision
end ModalDL.Time
