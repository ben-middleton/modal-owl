import ModalDL.Time.Modal

/-! Optional dictionaries of ordinary finite state machines, indexed in
a fixed order. Each state has a finite, injective binary-tree name. -/
namespace ModalDL.Time
open DL Roles

variable {A Q : Type} {s : Sig} {m : Nat}

structure Bank (A : Type) where
  machine : A → NFA A
  name : ∀ a, (machine a).Q → D
  inj : ∀ a q r, name a q = name a r → q = r

def Bank.correct (b : Bank A) (R : Rules A) := machines R b.machine

def mark (f : Q → D) : Q ⊕ Q → D
  | .inl q => .tag 0 (f q)
  | .inr q => .tag 1 (f q)

def Bank.liftName (b : Bank (Role s)) :
    ∀ a : Node s m, (lifted b.machine a).Q → D
  | .base r => mark (b.name r)
  | .aux _ _ | .universal => switch

def Bank.lift (b : Bank (Role s)) : Bank (Node s m) where
  machine := lifted b.machine
  name := b.liftName
  inj := by
    intro a
    cases a with
    | base r =>
      change ∀ q p : (b.machine r).Q ⊕ (b.machine r).Q, mark (b.name r) q = mark (b.name r) p → q = p
      intro q p
      cases q <;> cases p <;> simp [mark,D.tag] <;> exact b.inj r _ _
    | aux | universal => exact switch_inj

theorem Bank.lift_correct (b : Bank (Role s)) (t : Input s) (h : b.correct (source t.roles)) :
    b.lift.correct (target (Target.reduce t)) := reduce_machines t h

def Bank.empty (A : Type) : Bank A :=
  ⟨NFA.singleton,fun _ => switch,fun _ => switch_inj⟩

theorem Bank.empty_correct : (Bank.empty (Role s)).correct (source []) := by
  intro r w
  rw [empty,NFA.singleton_language]
  constructor
  · rintro rfl; exact Derives.same _
  · exact fun g => Derives.terminal g (by simp [source])

namespace Enc
open D

def extra : Fresh s m → D
  | .home => tag 0
  | .spoke a => tag 1 (person a)
  | .step i => tag 2 (column i)
  | .witness i => tag 3 (fin i)

def orient : Node s m → D
  | .base r => tag 0 (role r)
  | .aux a b => tag 1 (pair (extra a) (switch b))
  | .universal => tag 2

def symbol (f : A → D) : Option A → D
  | none => num 0
  | some a => tag 1 (f a)

def arc (f : A → D) (q : Q → D) (e : Arc Q A) :=
  pair (q e.src) (pair (symbol f e.sym) (q e.dst))

def automaton (f : A → D) (M : NFA A) (q : M.Q → D) :=
  pair (q M.start) (pair (seq q M.final) (seq (arc f q) M.arcs))

def bank (f : A → D) (l : List A) (b : Bank A) :=
  seq (fun a => automaton f (b.machine a) (b.name a)) l

def oldBank (b : Bank (Role s)) := bank role (originals s) b
def newBank (b : Bank (Node s m)) := bank orient (alphabet s m) b

end Enc

namespace Compiler
open Prog

def expandArc :=
  let a := tag 0 current.left
  let b := tag 0 current.right.right
  let c := tag 1 current.right.right
  let label := current.right.left
  let ordinary := tests label 0 (num 0) (tag 1 (tag 0 label.right))
  let via := fun i => tag 1 (tag 1 (both (tag 0) (num i)))
  both (both a (both ordinary b))
    (test label (tag 1 (tag 2))
      (array [both a (both (via 0) c),both c (both (via 1) b)]) (num 0))

theorem expandArc_eval (q : Q → D) (a : Arc Q (Role s)) (x) :
    expandArc.run (.pair x (Enc.arc Enc.role q a)) =
      D.seq (Enc.arc (Enc.orient (m:=m)) (mark q)) (NFA.extendArc a) := by
  cases a with
  | mk p sym r =>
    cases sym with
    | none => rfl
    | some a => cases a <;> rfl

def expandMachine :=
  both (tag 0 current.left)
    (both (map current.right.left (tag 0 current)) (bind current.right.right expandArc))

theorem machine_eval (M : NFA (Role s)) (q : M.Q → D) (x) :
    expandMachine.run (.pair x (Enc.automaton Enc.role M q)) =
      Enc.automaton (Enc.orient (m:=m)) M.extend (mark q) :=
  pair_congr rfl (pair_congr (map_to (a:=q) rfl (fun _ _ => rfl))
    (bind_to (a:=Enc.arc Enc.role q) rfl (fun e _ => expandArc_eval q e _)))

def singleton (a : Prog) :=
  both (num 0) (both (array [num 1]) (array [both (num 0) (both (tag 1 a) (num 1))]))

theorem singleton_eval {p : Prog} {x} {f : A → D} {a}
    (h : p.run x = f a) :
    (singleton p).run x = Enc.automaton f (NFA.singleton a) switch := by
  simp only [singleton,run_array_cons,run_array_nil,run_both,run_tag,h]
  rfl

def originals (roles : Prog) :=
  append (append (array [tag 2,tag 3]) (map roles (tag 0 current))) (map roles (tag 1 current))

theorem originals_eval (s : Sig) {roles : Prog} {x} (h : roles.run x = Enc.directory s.roles) :
    (originals roles).run x = D.seq Enc.role (Roles.originals s) :=
  app_eval (app_eval rfl (map_to h (fun _ _ => rfl))) (map_to h (fun _ _ => rfl))

def emptyBank (roles : Prog) := map (originals roles) (singleton current)

theorem emptyBank_eval (s : Sig) {roles : Prog} {x} (h : roles.run x = Enc.directory s.roles) :
    (emptyBank roles).run x = Enc.oldBank (Bank.empty (Role s)) :=
  map_eval _ _ _ Enc.role _ _ (originals_eval s h) (fun _ _ => rfl)

end Compiler
end ModalDL.Time
