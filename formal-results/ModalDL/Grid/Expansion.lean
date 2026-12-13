import ModalDL.Grid.Semantics

namespace ModalDL.Grid.Code
open DL Lower
variable {n : Nat} (g : Site)

def meaning (i : Nat) : Step → Rel g.X
  | none => Line g.track (2^i)
  | some d => if i=0 then g.move d else Across g.track (g.move d) (2^(i-1))

def expand (n : Nat) : M n where
  Obj := g.X
  inhabited := ⟨g.anchor⟩
  name := fun _ => g.anchor
  atom := fun i => g.label (Mark.read i)
  edge := fun r x y => ∃ i s, r=slot i s ∧ meaning g i.val s x y

theorem at_slot (i : Fin (n+2)) (s) (x y) :
    (expand g n).edge (slot i s) x y ↔ meaning g i.val s x y := by
  constructor
  · rintro ⟨j,t,h,u⟩
    obtain ⟨rfl,rfl⟩ := slot_inj h
    exact u
  · exact fun u => ⟨i,s,rfl,u⟩

theorem at_power (i : Fin (n+1)) (x y) :
    (expand g n).edge (power i) x y ↔ Line g.track (2^i.val) x y := at_slot ..

theorem at_mixed (i : Fin (n+1)) (d x y) :
    (expand g n).edge (mixed i d) x y ↔ Across g.track (g.move d) (2^i.val) x y := by
  rw [mixed,at_slot,meaning]
  simp

theorem at_base (n s x y) : (expand g n).edge (base n s) x y ↔ g.edge s x y := by
  rw [base,at_slot]
  cases s with
  | some => rfl
  | none =>
    change Line g.track 1 x y ↔ g.track x y
    simp [Line]

theorem inverse (n) : site (expand g n) = g := by
  have e : (site (expand g n)).edge = g.edge := by
    funext s x y
    exact propext (at_base g n s x y)
  have k : (site (expand g n)).label = g.label := by
    funext p
    change g.label (Mark.read p.id) = _
    rw [Mark.read_id]
  change Site.mk g.X g.anchor (site (expand g n)).edge (site (expand g n)).label = _
  rw [e,k]

theorem satisfies (n) : Hierarchy (expand g n) := by
  constructor
  · intro d
    simp only [parallel,closes,at_mixed,at_base]
    exact ⟨fun p q r l h => ⟨1,0,q,r,rfl,⟨q,l,rfl⟩,h,rfl⟩,
      fun p q r l h => ⟨0,1,p,q,rfl,rfl,l,r,h,rfl⟩⟩
  · intro i p q r l h
    rw [at_power] at *
    rw [Fin.val_succ,Nat.pow_succ,Nat.mul_two,line_add]
    exact ⟨q,l,h⟩
  · intro i d
    simp only [parallel,closes,at_power,at_mixed,Fin.val_succ,Fin.coe_castSucc]
    rw [Nat.pow_succ,Nat.mul_two]
    exact ⟨fun p q r l h => (across_add ..).mpr (.inl ⟨q,l,h⟩),
      fun p q r l h => (across_add ..).mpr (.inr ⟨q,l,h⟩)⟩

end ModalDL.Grid.Code
