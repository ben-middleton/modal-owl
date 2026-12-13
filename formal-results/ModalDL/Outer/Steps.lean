import ModalDL.Outer.Alignment

/-! The address step roles already link the centres of adjacent slices.
Extend them to bijections of the entire slices, preserving the rigid names
and the modal bits. No new role, inclusion or chain is needed. -/
namespace ModalDL.Outer
open DL Target Address
variable {s : Sig} {m : Nat} {d : DataMap} {l : Model s m d} {t : Flat s m}

def stepRules (i : Digit s m) : Theory s m :=
  let r := Letter.step (s:=s) i
  [.func (.rev r),
   .sub (.neg (digit i)) (.some (.fwd r) (digit i)),
   .sub (digit i) (.some (.rev r) (.neg (digit i)))] ++
  (List.finRange s.names).flatMap (fun a => carry (.fwd r) (tag (.inl a))) ++
  (List.finRange m).flatMap (fun j => carry (.fwd r) (flag j))

def balance (s : Sig) (m : Nat) : Theory s m :=
  (columns s.names m).flatMap stepRules

structure Balanced (l : Model s m d) : Prop where
  inj : ∀ i x y z, l.edge (.step i) y x → l.edge (.step i) z x → y = z
  up : ∀ i x, l.code x i = false → ∃ y, l.edge (.step i) x y ∧ l.code y i = true
  down : ∀ i x, l.code x i = true → ∃ y, l.edge (.step i) y x ∧ l.code y i = false
  keep : ∀ i x y, l.edge (.step i) x y → Agree l x y

theorem balance_iff (l : Model s m d) : l.sat (balance s m) ↔ Balanced l := by
  simp only [balance,stepRules,sat_for,mem_columns,forall_const,sat_append,sat_cons,sat_nil,
    and_true,fin_mem,carry_iff,Model.holds,Model.atC,Model.rel,digit]
  constructor
  · intro h
    refine ⟨fun i => (h i).1.1.1,?_,?_,fun i x y e =>
      ⟨fun a => (h i).1.2 a x y e,(bits_eq ..).mpr (fun j => (h i).2 j x y e)⟩⟩
    · simpa only [code_true,code_false] using fun i => (h i).1.1.2.1
    · simpa only [code_true,code_false] using fun i => (h i).1.1.2.2
  · intro h i
    refine ⟨⟨⟨h.inj i,?_,?_⟩,fun a x y e => (h.keep i x y e).1 a⟩,
      fun j x y e => (bits_eq ..).mp (h.keep i x y e).2 j⟩
    · simpa only [code_true,code_false] using h.up i
    · simpa only [code_true,code_false] using h.down i

namespace Balanced
variable (z : Packed t l) (b : Balanced l)
include z b

private theorem back (i : Digit s m) (w v : Center l)
    (h : erase i (l.code w.val) = l.code v.val) (on : l.code w.val i = true)
    (x : Cut.Obj w) : ∃ y : Cut.Obj v, l.edge (.step i) y.val x.val := by
  obtain ⟨y,e,off⟩ := b.down i x.val (by rw [x.property,on])
  refine ⟨⟨y,Eq.trans ?_ h⟩,e⟩
  exact ((erase_iff ..).mpr ⟨off,fun j ne => by
    rw [←x.property]; exact (z.layout.keep i j ne _ _ e).symm⟩).symm

private theorem link (i : Digit s m) (w v : Center l)
    (h : erase i (l.code w.val) = l.code v.val) (on : l.code w.val i = true) :
    Nonempty (Link (p:=t.problem d) z.state w v) := by
  have R := b.back z i w v h on
  let f (x : Cut.Obj w) := (R x).choose
  have edge (x : Cut.Obj w) : l.edge (.step i) (f x).val x.val := (R x).choose_spec
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro x
    have eq := ((Cut.slice z.layout z.data v).agree (Cut.slice z.layout z.data w)
      z.layout (f x) x).mp (b.keep i _ _ (edge x))
    exact ⟨fun a => (eq.1 a).symm,eq.2.symm⟩
  · intro x y eq
    have e := edge x
    change f x = f y at eq
    rw [eq] at e
    exact Subtype.ext (z.layout.func i _ _ _ e (edge y))
  · intro y
    have eq := (erase_iff ..).mp h
    obtain ⟨x,e,hi⟩ := b.up i y.val (by rw [y.property,eq.1])
    have hx : l.code x = l.code w.val := by
      funext j
      by_cases ne : j = i
      · subst j; exact hi.trans on.symm
      · rw [←z.layout.keep i j ne _ _ e,y.property]
        exact (eq.2 j ne).symm
    exact ⟨⟨x,hx⟩,Subtype.ext (b.inj i _ _ _ (edge ⟨x,hx⟩) e)⟩

private theorem clear (js : List (Digit s m)) (w : Center l)
    (support : ∀ j, l.code w.val j = true → j ∈ js) :
    ∃ v : Center l, (∀ j, l.code v.val j = false) ∧ Nonempty (Link (p:=t.problem d) z.state w v) := by
  induction js generalizing w with
  | nil =>
    refine ⟨w,fun i => ?_,⟨Alignment.refl ..⟩⟩
    cases h : l.code w.val i
    · rfl
    · exact (List.not_mem_nil (support i h)).elim
  | cons j js ih =>
    cases h : l.code w.val j with
    | false =>
      refine ih w (fun i hi => (List.mem_cons.mp (support i hi)).resolve_left ?_)
      rintro rfl
      exact Bool.false_ne_true (h.symm.trans hi)
    | true =>
      obtain ⟨x,e,hx,off⟩ := z.layout.parent j w.val w.property h
      let u : Center l := ⟨x,hx⟩
      have code : erase j (l.code w.val) = l.code x :=
        (erase_iff ..).mpr ⟨off,fun i ne => (z.layout.keep j i ne x w.val e).symm⟩
      obtain ⟨a⟩ := b.link z j w u code h
      obtain ⟨v,hv,⟨k⟩⟩ := ih u (by
        intro i hi
        have ne : i ≠ j := by rintro rfl; exact Bool.false_ne_true (off.symm.trans hi)
        exact (List.mem_cons.mp (support i (((erase_iff ..).mp code).2 i ne |>.trans hi))).resolve_left ne)
      exact ⟨v,hv,⟨a.trans k⟩⟩

theorem links (w v : Center l) : Nonempty (Link (p:=t.problem d) z.state w v) := by
  obtain ⟨x,hx,⟨a⟩⟩ := b.clear z (columns ..) w (fun i _ => mem_columns i)
  obtain ⟨y,hy,⟨k⟩⟩ := b.clear z (columns ..) v (fun i _ => mem_columns i)
  have eq : x = y := Subtype.ext ((z.layout.anchor _ x.property hx).trans
    (z.layout.anchor _ y.property hy).symm)
  subst y
  exact ⟨a.trans k.inverse⟩
end Balanced

end ModalDL.Outer
