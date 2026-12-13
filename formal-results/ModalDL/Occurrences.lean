import ModalDL.DirectLaws

/-! The ordinary interpretation has one object per occurrence and the
same values of every data property. Ordinary edges remain in a single
summand. The new role relates occurrences by equality of identity. -/
namespace ModalDL.Direct.Union
open DL
variable {s : Sig} {d : DataMap} (f : Frame s d)
abbrev Occ := (w : f.World) × (f.loc w).Obj

def same (x y : Occ f) := f.id x.fst x.snd = f.id y.fst y.snd

def edges (r : R s) (x y : Occ f) :=
  ∃ z, y = ⟨x.fst,z⟩ ∧ (f.loc x.fst).edges r x.snd z

def combined (i : R (more s)) : Occ f → Occ f → Prop :=
  Fin.lastCases (motive:=fun _ => Occ f → Occ f → Prop) (same f) (edges f) i

def model : Model s d where
  loc := {
    Obj := Occ f
    inhabited := ⟨⟨f.point,Classical.choice (f.loc f.point).inhabited⟩⟩
    name := fun a => ⟨f.point,(f.loc f.point).name a⟩
    atom := fun i x => (f.loc x.fst).atom i x.snd
    edges := combined f
    row := fun x => (f.loc x.fst).row x.snd
    bottom := fun x => (f.loc x.fst).bottom x.snd
  }
  bits := fun _ i => Fin.elim0 i

theorem same_iff (x y : Occ f) :
    (model f).loc.rel (fresh s) x y ↔ same f x y := by
  change combined f (Fin.last s.roles) x y ↔ _
  rw [combined,Fin.lastCases_last]

theorem old_iff (r : R s) (x y : Occ f) :
    (model f).loc.edges r.castSucc x y ↔ edges f r x y := by
  change combined f r.castSucc x y ↔ _
  rw [combined,Fin.lastCases_castSucc]

theorem within (r : R s) (x y : Occ f) (h : (model f).loc.edges r.castSucc x y) :
    x.fst = y.fst := by
  obtain ⟨z,rfl,_⟩ := (old_iff f r x y).mp h
  rfl

theorem edge_iff (r : R s) (w) (x y : (f.loc w).Obj) :
    (model f).loc.edges r.castSucc ⟨w,x⟩ ⟨w,y⟩ ↔ (f.loc w).edges r x y := by
  rw [old_iff]
  constructor
  · rintro ⟨z,e,g⟩
    have eq : y = z := eq_of_heq (Sigma.mk.inj e).2
    subst z
    exact g
  · exact fun h => ⟨_,rfl,h⟩

theorem equivalence : eqv (model f) := by
  rw [eqv_iff]
  simp only [same_iff]
  exact ⟨fun _ => rfl,fun _ _ e => Eq.symm e,fun _ _ _ e g => Eq.trans e g⟩

def span : Span f (model f) where
  put := Sigma.mk
  inj := fun _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  all := fun y => ⟨y.fst,y.snd,rfl⟩
  actual := fun _ => rfl
  atoms := fun _ _ _ => Iff.rfl
  rows := fun _ _ => rfl
  rel := by
    intro r h w x y
    cases r with
    | top => exact (h rfl).elim
    | fwd a => exact edge_iff f a w x y
    | rev a => exact edge_iff f a w y x
    | bot => rfl
  inside := by
    rintro r h w x ⟨v,y⟩ e
    have k : w = v := by
      cases r with
      | top => exact (h rfl).elim
      | bot => exact False.elim e
      | fwd a => exact within f a ⟨w,x⟩ ⟨v,y⟩ e
      | rev a => exact (within f a ⟨v,y⟩ ⟨w,x⟩ e).symm
    subst v
    exact ⟨y,rfl⟩
  forth := fun w x v y e => (same_iff f _ _).mpr e
  back := fun _ _ z h => ⟨z.fst,z.snd,(same_iff f _ _).mp h,rfl⟩

theorem forward {t : Input s} (ok : Fragment t) (p : Holds t d) : Ordinary (reduce t) d := by
  obtain ⟨f,⟨g,h⟩,w,u⟩ := p
  exact ⟨model f,((span f).laws t ok).mpr ⟨equivalence f,g⟩,
    (span f).forward _ _ ok.here _ (fun _ => rfl) h,
    (span f).forward _ _ ok.there w (by simp) u⟩

end ModalDL.Direct.Union
