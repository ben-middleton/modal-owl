import ModalDL.Bundle

/-! Expansion of the rows at a Boolean address. In an active shadow we
can use the entire stored row. An inactive shadow can be empty. -/
namespace ModalDL.Target.Bundle
open DL Address
variable {s : Sig} {m : Nat} {d : DataMap} {t : Flat s m} (b : Bundle t d)

theorem main_eq (x : b.Obj) :
    b.model.row x main = (b.world x.fst).loc.row x.snd := by
  funext p v
  cases p with
  | some a => rfl
  | none => exact propext (iff_of_false id ((b.world x.fst).loc.bottom x.snd v))

theorem stored_eq (x : b.Obj) (a) : b.model.row x (stored a) = b.values x a := by
  funext p v
  cases p with
  | some r => rfl
  | none => exact propext (iff_of_false id ((b.world x.fst).loc.bottom _ v))

theorem shadow_iff (x : b.Obj) (g a p v) :
    b.model.dat (shadow g a p) x v ↔ b.separated x g ∧ b.values x a p v := by
  cases p with
  | some r => rfl
  | none => exact iff_of_false id (fun h => (b.world x.fst).loc.bottom _ v h.2)

theorem pools (a : Fin s.names) (u : Test s) : Pools b.model a u := by
  constructor
  · intro x v h
    change b.model.row x (stored a) u.prop v
    rw [b.stored_eq]
    exact (pool.member _ _ v h).1
  · exact fun x => pool.small (b.values x a) u
  · intro x hx
    rw [b.stored_eq]
    constructor
    · intro hu
      refine ⟨b.person x.fst (.inl a),⟨hx,rfl⟩,?_⟩
      rw [b.main_eq]
      exact hu
    · rintro ⟨y,⟨_,rfl⟩,hu⟩
      rw [b.main_eq] at hu
      exact hu

theorem parts (g : Guard s) (a : Fin s.names) (u : Test s) : Parts b.model g a u := by
  refine ⟨fun _ _ h => h.2,?_,?_⟩
  · intro x v h
    exact (b.shadow_iff ..).mpr ⟨h.1,(pool.member _ _ v h.2).1⟩
  · intro x hx test
    rw [b.stored_eq] at test
    exact count_mono (fun _ h => ⟨⟨hx,h.1⟩,h.2⟩) (pool.enough _ _ test)

theorem data : DataOK t b.model := by
  refine ⟨?_,?_,fun a u _ => b.pools a u,?_,?_,fun g a u _ => b.parts g a u⟩
  · intro x r hr
    rw [b.main_eq]
    exact (b.state x.fst).property.datas _ _ hr
  · intro a x r hr
    rw [b.stored_eq]
    exact (b.state x.fst).property.datas _ _ hr
  · intro g x v ha hb
    obtain ⟨e,u⟩ := (b.shadow_iff ..).mp ha
    exact e v u ((b.shadow_iff ..).mp hb).2
  · intro g a x r hr
    have h : r.holds d (b.values x a) := (b.state x.fst).property.datas _ _ hr
    cases r with
    | sub p q =>
      intro v e
      obtain ⟨z,u⟩ := (b.shadow_iff ..).mp e
      exact (b.shadow_iff ..).mpr ⟨z,h v u⟩
    | apart p q =>
      exact fun v e f => h v ((b.shadow_iff ..).mp e).2 ((b.shadow_iff ..).mp f).2
    | range p u => exact fun v e => h v ((b.shadow_iff ..).mp e).2

noncomputable def center (c : Index s m) : Center b.model := ⟨b.root c,rfl⟩

theorem covers (w : Center b.model) : ∃ c, w = b.center c :=
  ⟨w.val.fst,Subtype.ext w.property⟩

theorem pair_inj (c : Index s m) (x y : (b.world c).loc.Obj)
    (e : (⟨c,x⟩ : b.Obj) = ⟨c,y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj e).2

noncomputable def slice (c : Index s m) : Slice t b.model (b.center c) (b.world c) where
  put := fun x => ⟨c,x⟩
  inj := b.pair_inj c
  atWorld := by intro x; rw [b.code,b.code]; rfl
  onto := by
    rintro ⟨v,y⟩ e
    rw [b.code,b.code] at e
    change v = c at e
    subst v
    exact ⟨y,rfl⟩
  names := fun _ => ⟨rfl,rfl⟩
  atoms := fun _ _ => Iff.rfl
  labels := fun _ => b.labels _
  edges := by
    intro r x y
    constructor
    · rintro ⟨z,eq,g⟩
      rw [b.pair_inj c y z eq]
      exact g
    · exact fun g => ⟨y,rfl,g⟩
  data := by
    intro x u _
    rw [b.main_eq]

theorem keys : b.model.sat (keyRules t) := by
  rw [keys_iff]
  intro k hk a z w
  obtain ⟨c,rfl⟩ := b.covers w
  apply ((b.slice c).key b.layout k hk a z).mpr
  intro ha hz obj
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  apply (b.state c).property.keys k hk a z ha hz obj
  intro p hp
  apply Classical.byContradiction
  intro n
  exact no ⟨p,hp,fun v f g => n ⟨v,f,g⟩⟩

end ModalDL.Target.Bundle
