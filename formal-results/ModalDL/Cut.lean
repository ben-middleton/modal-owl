import ModalDL.Data

/-! Read a local interpretation at a centre. When several rigid names
denote the same object we may use any one of its stored rows. All
observations agree with the row on the object itself. -/
namespace ModalDL.Target
open DL Address
namespace Cut

variable {s : Sig} {m : Nat} {d : DataMap} {l : Model s m d} {t : Flat s m}

abbrev Obj (w : Center l) := {x : l.Obj // l.code x = l.code w.val}

noncomputable def name (h : Layout l) (w : Center l) (i : Person s) : Obj w :=
  ⟨Classical.choose (h.total i w.val w.property),
    (h.sameSpoke (Classical.choose_spec (h.total i w.val w.property))).symm⟩

theorem spoke (h : Layout l) (w : Center l) (i) :
    l.edge (.spoke i) w.val (name h w i).val :=
  Classical.choose_spec (h.total i w.val w.property)

noncomputable def row (h : Layout l) (w : Center l) (x : Obj w) : Row s d := by
  classical
  exact if e : ∃ a, name h w (.inl a) = x then l.recovered w.val (Classical.choose e)
    else l.row x.val main

theorem row_eq (h : Layout l) (w : Center l) (x : Obj w) :
    (∃ a, name h w (.inl a) = x ∧ row h w x = l.recovered w.val a) ∨
      row h w x = l.row x.val main := by
  rw [row]
  split
  · rename_i he
    exact Or.inl ⟨_,Classical.choose_spec he,rfl⟩
  · exact Or.inr rfl

theorem rigid_row (h : Layout l) (w : Center l) (i : Fin s.names) :
    ∃ a, name h w (.inl a) = name h w (.inl i) ∧
      row h w (name h w (.inl i)) = l.recovered w.val a := by
  have g : ∃ a, name h w (.inl a) = name h w (.inl i) := ⟨i,rfl⟩
  rw [row,dif_pos g]
  exact ⟨_,Classical.choose_spec g,rfl⟩

noncomputable def take (h : Layout l) (w : Center l) : Marked s d m where
  loc := {
    Obj := Obj w
    inhabited := ⟨⟨w.val,rfl⟩⟩
    name := name h w
    atom := fun i x => l.unary (.old i) x.val
    edges := fun r x y => l.edge (.old r) x.val y.val
    row := row h w
    bottom := by
      intro x v
      rcases row_eq h w x with ⟨a,_,g⟩ | g
      · rw [g]; exact fun hx => hx.1
      · rw [g]; exact id
  }
  bits := fun x => l.bits x.val

theorem row_laws (h : Layout l) (ok : DataOK t l) (w : Center l) :
    ∀ x, ∀ b ∈ t.task.datas, b.holds d ((take h w).loc.row x) := by
  intro x b hb
  change b.holds d (row h w x)
  rcases row_eq h w x with ⟨a,_,g⟩ | g
  · rw [g]; exact ok.laws w.val a b hb
  · rw [g]; exact ok.main x.val b hb

noncomputable def slice (h : Layout l) (ok : DataOK t l) (w : Center l) :
    Slice t l w (take h w) where
  put := Subtype.val
  inj := fun _ _ e => Subtype.ext e
  atWorld := Subtype.property
  onto := fun y hy => ⟨⟨y,hy⟩,rfl⟩
  names := spoke h w
  atoms := fun _ _ => Iff.rfl
  labels := fun _ => rfl
  edges := fun _ _ _ => Iff.rfl
  data := by
    intro x u hu
    change u.holds d (l.row x.val main) ↔ u.holds d (row h w x)
    rcases row_eq h w x with ⟨a,rfl,eq⟩ | eq
    · rw [eq,ok.test w.val a u hu,(ok.pool a u hu).sync w.val w.property]
      constructor
      · exact fun h' => ⟨_,spoke h w _,h'⟩
      · rintro ⟨y,hy,hv⟩
        rw [h.unique _ _ _ _ hy (spoke h w _)] at hv
        exact hv
    · rw [eq]

end Cut
end ModalDL.Target
