import ModalDL.Batch

/-! Combining models of independent signatures on one nonempty domain.
Only the existence of one active component at a time is required. -/
namespace ModalDL.Lower
open DL Roles
variable {s : Sig} {X Y : Type} {d : DataMap}

structure Piece (s : Sig) (X : Type) where
  name : Fin s.names → X
  atom : Nat → X → Prop
  edge : R s → X → X → Prop

def Piece.full (p : Piece s X) (x : X) : Model s :=
  ⟨X,⟨x⟩,p.name,p.atom,p.edge⟩

def empty (s : Sig) (x : X) : Piece s X :=
  ⟨fun _ => x,fun _ _ => False,fun _ _ _ => False⟩

def one (l : Local s d) : Frame s d where
  World := Unit
  loc := fun _ => l
  ID := l.Obj
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl
  point := ()

namespace Batch
variable (b : Batch)

noncomputable def store {K : Fin b.count → Type} (address : ∀ i, K i → Nat)
    (value : ∀ i, K i → Y) (fallback : Y) (z : Nat) : Y := by
  classical
  exact if h : ∃ p : (i : Fin b.count) × K i, b.code p.fst (address p.fst p.snd) = z then
    value (Classical.choose h).fst (Classical.choose h).snd
    else fallback

theorem lookup {K : Fin b.count → Type} (address : ∀ i, K i → Nat)
    (value : ∀ i, K i → Y) (fallback : Y)
    (inj : ∀ i x y, address i x = address i y → x = y) (i) (x : K i) :
    b.store address value fallback (b.code i (address i x)) = value i x := by
  have h : ∃ p : (j : Fin b.count) × K j,
      b.code p.fst (address p.fst p.snd) = b.code i (address i x) := ⟨⟨i,x⟩,rfl⟩
  rw [store,dif_pos h]
  have e : Classical.choose h = ⟨i,x⟩ := by
    have z := Classical.choose_spec h
    generalize Classical.choose h = p at *
    obtain ⟨j,y⟩ := p
    have a : j = i := b.code_block _ _ _ _ z
    subst j
    exact congrArg (Sigma.mk i) (inj i y x (b.code_inj i _ _ z))
  rw [e]

variable (x : X) (on : Fin b.count → Prop)
    (cell : ∀ i, Piece (b.item i).sig X)

def interpretation (i : Fin b.count) : Nat → X → Prop
  | 0, _ => on i
  | 1, _ => ¬on i
  | j+2, a => (cell i).atom j a

noncomputable def join (d : DataMap) : Local b.sig d where
  Obj := X
  inhabited := ⟨x⟩
  name := fun i => match i with
    | .inl a => b.store (K:=fun i => Fin (b.item i).sig.names) (fun _ => Fin.val)
        (fun j => (cell j).name) x a.val
    | .inr a => Fin.elim0 a
  atom := b.store (fun _ => id) (b.interpretation on cell) (fun _ => False)
  edges := fun a => b.store (K:=fun i => R (b.item i).sig) (fun _ => Fin.val)
    (fun i => (cell i).edge) (fun _ _ => False) a.val
  row := fun _ _ _ => False
  bottom := fun _ _ => id

theorem joined_name (d) (i) (a : Fin (b.item i).sig.names) :
    (b.join x on cell d).rigid ((b.symbols i).person a) = (cell i).name a :=
  b.lookup (K:=fun i => Fin (b.item i).sig.names) (fun _ => Fin.val)
    (fun j => (cell j).name) x (fun _ _ _ e => Fin.ext e) i a

theorem joined_atom (d) (i : Fin b.count) (a : Nat) :
    (b.join x on cell d).atom (b.code i a) = b.interpretation on cell i a :=
  b.lookup (fun _ => id) (b.interpretation on cell) (fun _ => False)
    (fun _ _ _ e => e) i a

theorem joined_role (d) (i) (r : R (b.item i).sig) :
    (b.join x on cell d).edges ((b.symbols i).prop r) = (cell i).edge r :=
  b.lookup (K:=fun i => R (b.item i).sig) (fun _ => Fin.val) (fun j => (cell j).edge)
    (fun _ _ => False) (fun _ _ _ e => Fin.ext e) i r

theorem restrict_join (d i) :
    (b.symbols i).restrict (b.join x on cell d) = (cell i).full x := by
  have a (j) : (b.join x on cell d).atom ((b.symbols i).atom j) = (cell i).atom j :=
    b.joined_atom x on cell d i (j+2)
  unfold Map.restrict
  rw [funext (b.joined_name x on cell d i),funext a,funext (b.joined_role x on cell d i)]
  rfl

theorem joined_G (d i y) :
    eval (one (b.join x on cell d)) (b.G i) () y ↔ on i := by
  change (b.join x on cell d).atom (b.code i 0) y ↔ _
  rw [b.joined_atom]
  rfl

theorem joined_H (d i y) :
    eval (one (b.join x on cell d)) (b.H i) () y ↔ ¬on i := by
  change (b.join x on cell d).atom (b.code i 1) y ↔ _
  rw [b.joined_atom]
  rfl

end Batch
end ModalDL.Lower
