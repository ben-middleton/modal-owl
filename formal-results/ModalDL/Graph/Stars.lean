import ModalDL.Balance.Matching

/-!
A star specifies an object's colour and a list of distinct required
successors, recorded by colour and edge label. An edge with a return
mark is selected also by its other endpoint. No self-pair occurs on
these lists. A self-pair is part of the local unary information.
-/
namespace ModalDL.Graph
open DL Balance
variable {C E X : Type}

structure Arrow (C E : Type) where
  dest : C
  edge : E
  joint : Bool

structure Star (C E : Type) where
  src : C
  list : List (Arrow C E)

structure Key (C E : Type) where
  src : C
  dest : C
  edge : E

structure Reverse (E : Type) where
  inv : E → E
  twice : ∀ e, inv (inv e)=e

def Key.rev (k : Key C E) (r : Reverse E) : Key C E := ⟨k.dest,k.src,r.inv k.edge⟩

@[simp] theorem Key.twice (k : Key C E) (r : Reverse E) : (k.rev r).rev r=k := by
  simp [rev,r.twice]

namespace Star
variable (s : Star C E)

abbrev Pos := Fin s.list.length
def get (i : s.Pos) := s.list.get i
def dest (i : s.Pos) := (s.get i).dest
def link (i : s.Pos) := (s.get i).edge
def shared (i : s.Pos) := (s.get i).joint=true
def key (i : s.Pos) : Key C E := ⟨s.src,s.dest i,s.link i⟩

def asks (c : C) := ∃ i, s.dest i=c
def sends (k : Key C E) := ∃ i, s.shared i ∧ s.key i=k

def privateTo (c : C) (i : s.Pos) := ¬s.shared i ∧ s.dest i=c
noncomputable def requests (c : C) :=
  Balance.choose (s.privateTo c) (List.finRange s.list.length)

theorem member (c) (i : s.Pos) : i ∈ s.requests c ↔ s.privateTo c i := by
  rw [requests,mem_choose]
  exact and_iff_right (fin_mem i)

structure Valid (one : C → Prop) (m : Nat) : Prop where
  length : s.list.length ≤ m
  unequal : ∀ i, one (s.dest i) ∨ s.shared i → s.dest i ≠ s.src
  separate : ∀ i j, s.dest i=s.dest j → one (s.dest i) ∨ s.shared i ∧ s.shared j → i=j

end Star

def quota (m : Nat) := 6*m+1

structure Conditions (v : X → Star C E) (one : C → Prop) (m : Nat) (r : Reverse E) : Prop where
  valid : ∀ x, (v x).Valid one m
  single : ∀ x y, one (v x).src → (v x).src=(v y).src → x=y
  many : ∀ x, ¬one (v x).src → Count (quota m) (fun y => (v y).src=(v x).src)
  occurs : ∀ x i, ∃ y, (v y).src=(v x).dest i
  supply : ∀ x d, one (v x).src → Count ((v x).requests d).length
    (fun y => (v y).src=d ∧ ¬(v y).asks (v x).src)
  balances : ∀ k, size (fun x => (v x).sends k)=size (fun x => (v x).sends (k.rev r))

/-- A realization selects one endpoint for each entry in each list. -/
structure Wiring (v : X → Star C E) (r : Reverse E) where
  aim : ∀ x, (v x).Pos → X
  colour : ∀ x i, (v (aim x i)).src=(v x).dest i
  separate : ∀ x i j, aim x i=aim x j → i=j
  different : ∀ x i, aim x i≠x
  paired : ∀ x i, (v x).shared i →
    ∃ j : (v (aim x i)).Pos, aim (aim x i) j=x ∧ (v (aim x i)).link j=r.inv ((v x).link i)
  no_return : ∀ x i y j, aim x i=y → aim y j=x → (v x).shared i

end ModalDL.Graph
