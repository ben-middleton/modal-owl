import ModalDL.Machines

/-! S5 at the class-expression level. All quantifiers over worlds
retain the occurrence guard, including when an object exists in
only one local domain. -/
namespace ModalDL.DL.S5
variable {s : Sig} {d : DataMap} (f : Frame s d) (c : Expr s)

theorem dual (w x) : eval f c.box w x ↔ ¬eval f (Term.dia c.neg) w x := by
  simp [Term.box,Term.dia,eval]

theorem T (w x) : eval f c.box w x → eval f c w x := fun h => h w x rfl

theorem possible (w x) : eval f c w x → eval f c.dia w x :=
  fun h => ⟨w,x,rfl,h⟩

theorem dia_agree {w v x y} (e : f.id w x = f.id v y) :
    eval f c.dia w x ↔ eval f c.dia v y := by
  simp only [Term.dia,eval,e]

theorem box_agree {w v x y} (e : f.id w x = f.id v y) :
    eval f c.box w x ↔ eval f c.box v y := by
  simp only [Term.box,eval,e]

theorem stable {p : Expr s} (a : ∀ {w v x y}, f.id w x = f.id v y →
    (eval f p w x ↔ eval f p v y)) (w x) :
    (eval f p.dia w x ↔ eval f p w x) ∧ (eval f p.box w x ↔ eval f p w x) := by
  exact ⟨⟨fun ⟨_,_,e,h⟩ => (a e).mpr h,possible f p w x⟩,
    ⟨T f p w x,fun h _ _ e => (a e).mp h⟩⟩

theorem collapse (w x) :
    (eval f c.dia.dia w x ↔ eval f c.dia w x) ∧
    (eval f c.dia.box w x ↔ eval f c.dia w x) ∧
    (eval f c.box.dia w x ↔ eval f c.box w x) ∧
    (eval f c.box.box w x ↔ eval f c.box w x) :=
  ⟨(stable f (dia_agree f c) w x).1,(stable f (dia_agree f c) w x).2,
    stable f (box_agree f c) w x⟩

theorem rigid {w v x y} (a : Fin s.names) (e : f.id w x = f.id v y) :
    eval f (.nom (.inl a)) w x ↔ eval f (.nom (.inl a)) v y := by
  constructor
  · rintro rfl
    exact f.inj v _ _ (e.symm.trans (f.rigid w v a))
  · rintro rfl
    exact f.inj w _ _ (e.trans (f.rigid v w a))

theorem nominal (a : Fin s.names) (w x) :
    (eval f (Term.dia (.nom (.inl a))) w x ↔ x = (f.loc w).rigid a) ∧
    (eval f (Term.box (.nom (.inl a))) w x ↔ x = (f.loc w).rigid a) :=
  stable f (rigid f a) w x

theorem necessary_instance (a : Fin s.names) :
    eval f c.box f.point ((f.loc f.point).rigid a) ↔
      ∀ w x, eval f (.nom (.inl a)) w x → eval f c w x := by
  constructor
  · intro h w x eq
    change x = (f.loc w).rigid a at eq
    subst x
    exact h w _ (f.rigid ..)
  · exact fun h w x e => h w x ((rigid f a e).mp rfl)

/-- The backward step in the Child and Adult example. -/
theorem return_witness (b : Expr s) (w x) (hc : eval f c w x)
    (hb : eval f b.dia w x) : eval f (Term.dia (.conj b c.dia)) w x := by
  obtain ⟨v,y,e,h⟩ := hb
  exact ⟨v,y,e,h,w,x,e.symm,hc⟩

/-- Read a formula using an arbitrary equivalence on worlds. -/
structure Access (f : Frame s d) where
  rel : f.World → f.World → Prop
  refl : ∀ w, rel w w
  symm : ∀ {u v}, rel u v → rel v u
  trans : ∀ {u v w}, rel u v → rel v w → rel u w

variable {f} (r : Access f)

def atWorld : Expr s → (w : f.World) → (f.loc w).Obj → Prop
  | .top, _, _ => True
  | .atom i, w, x => (f.loc w).atom i x
  | .label i, _, _ => nomatch i
  | .nom a, w, x => x = (f.loc w).name a
  | .neg a, w, x => ¬atWorld a w x
  | .conj a b, w, x => atWorld a w x ∧ atWorld b w x
  | .ex p a, w, x => ∃ y, (f.loc w).rel p x y ∧ atWorld a w y
  | .ge k p a, w, x => Count k (fun y => (f.loc w).rel p x y ∧ atWorld a w y)
  | .self p, w, x => (f.loc w).rel p x x
  | .data t, w, x => t.holds d ((f.loc w).row x)
  | .modal .dia a, w, x => ∃ v y, r.rel w v ∧ f.id w x = f.id v y ∧ atWorld a v y
  | .modal .box a, w, x => ∀ v y, r.rel w v → f.id w x = f.id v y → atWorld a v y

def restrict : Frame s d where
  World := {w : f.World // r.rel f.point w}
  loc w := f.loc w.val
  ID := f.ID
  id w := f.id w.val
  inj w := f.inj w.val
  rigid w v := f.rigid w.val v.val
  point := ⟨f.point,r.refl _⟩

theorem restrict_truth (a : Expr s) (w : (restrict r).World) (x) :
    atWorld r a w.val x ↔ eval (restrict r) a w x := by
  induction a generalizing w x with
  | label i => exact nomatch i
  | neg a ih => exact not_congr (ih ..)
  | conj a b ih jh => exact and_congr (ih ..) (jh ..)
  | ex p a ih => exact exists_congr fun y => and_congr Iff.rfl (ih w y)
  | ge k p a ih => exact count_congr _ (fun y => and_congr Iff.rfl (ih w y))
  | modal m a ih =>
    cases m with
    | dia =>
      constructor
      · rintro ⟨v,y,h,e,g⟩
        exact ⟨⟨v,r.trans w.property h⟩,y,e,(ih ⟨v,r.trans w.property h⟩ y).mp g⟩
      · rintro ⟨v,y,e,g⟩
        exact ⟨v.val,y,r.trans (r.symm w.property) v.property,e,(ih v y).mpr g⟩
    | box =>
      constructor
      · intro h v y e
        exact (ih v y).mp (h _ _ (r.trans (r.symm w.property) v.property) e)
      · intro h v y hy e
        exact (ih ⟨v,r.trans w.property hy⟩ y).mpr (h ⟨v,r.trans w.property hy⟩ y e)
  | _ => rfl

end ModalDL.DL.S5
