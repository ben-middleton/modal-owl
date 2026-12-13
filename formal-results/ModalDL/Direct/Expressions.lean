import ModalDL.Direct.Surface

namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig} {d : Directory}

/-- An ordinary interpretation as a single world. -/
def one {dm : DataMap} (l : Local s dm) : Frame s dm where
  World := Unit
  point := ()
  loc _ := l
  ID := l.Obj
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl

variable {f : Frame s d.map} {l : Model s d.map} (e : Span f l)

theorem counts {a b : Type} (op : Comparison) (k : Nat) (p : a → Prop) (q : b → Prop)
    (u : a → b) (i : ∀ x y, u x = u y → x=y) (h : ∀ x, p x ↔ q (u x))
    (o : ∀ y, q y → ∃ x, u x=y) : op.holds k p ↔ op.holds k q := by
  have z (n) := count_transport n u i h o
  cases op <;> simp only [Comparison.holds,z]

theorem expression (c : Concept s) (k) (g : allow k c) (w x) (p : k=true → w=f.point) :
    truth d (one l.loc) (concept c) () (e.put w x) ↔ truth d f c w x := by
  induction c generalizing k w x with
  | top | bot => rfl
  | atom i => exact e.atoms i w x
  | oneOf as =>
    have eq := p g
    subst w
    refine exists_congr fun a => and_congr Iff.rfl ?_
    change e.put f.point x = l.loc.name a ↔ x = _
    rw [← e.actual]
    exact ⟨e.inj _ _ _,congrArg _⟩
  | neg _ ih => exact not_congr (ih k g w x p)
  | both _ _ ih jh => exact and_congr (ih k g.1 w x p) (jh k g.2 w x p)
  | either _ _ ih jh => exact or_congr (ih k g.1 w x p) (jh k g.2 w x p)
  | dataSome | dataOnly | dataValue | dataCard =>
    simp only [concept,truth,one,e.rows]
  | self r => exact e.rel r g w x x
  | value r a =>
    have eq := p g.2
    subst w
    change l.loc.rel (old r) (e.put f.point x) (l.loc.name a) ↔ _
    rw [← e.actual]
    exact e.rel r g.1 ..
  | card op n r a ih =>
    exact Iff.symm (counts op n (fun y => (f.loc w).rel r x y ∧ truth d f a w y)
      (fun y => l.loc.rel (old r) (e.put w x) y ∧ truth d (one l.loc) (concept a) () y)
      (e.put w) (e.inj w) (fun y =>
        and_congr (e.rel r g.1 w x y).symm (ih k g.2 w y p).symm)
      (fun y hy => e.inside r g.1 w x y hy.1))
  | some r a ih =>
    constructor
    · rintro ⟨y,b,h⟩
      obtain ⟨z,rfl⟩ := e.inside r g.1 w x y b
      exact ⟨z,(e.rel r g.1 ..).mp b,(ih k g.2 w z p).mp h⟩
    · rintro ⟨y,b,h⟩
      exact ⟨_,(e.rel r g.1 ..).mpr b,(ih k g.2 w y p).mpr h⟩
  | only r a ih =>
    constructor
    · intro h y b
      exact (ih k g.2 w y p).mp (h _ ((e.rel r g.1 ..).mpr b))
    · intro h y b
      obtain ⟨z,rfl⟩ := e.inside r g.1 w x y b
      exact (ih k g.2 w z p).mpr (h _ ((e.rel r g.1 ..).mp b))
  | possible c ih =>
    constructor
    · rintro ⟨z,r,h⟩
      obtain ⟨v,y,a,rfl⟩ := e.back w x z r
      exact ⟨v,y,a,(ih false g v y (by simp)).mp h⟩
    · rintro ⟨v,y,a,h⟩
      exact ⟨_,e.forth w x v y a,(ih false g v y (by simp)).mpr h⟩
  | necessary c ih =>
    constructor
    · intro h v y a
      exact (ih false g v y (by simp)).mp (h _ (e.forth w x v y a))
    · intro h z a
      obtain ⟨v,y,b,rfl⟩ := e.back w x z a
      exact (ih false g v y (by simp)).mpr (h v y b)

include e in
theorem fact_iff (a : Fact s) (h : actual a) :
    (fact a).holds d (one l.loc) ↔ a.holds d f := by
  cases a with
  | member i c =>
    change truth d (one l.loc) (concept c) () (l.loc.name i) ↔ _
    rw [← e.actual]
    exact expression e c true h f.point _ (fun _ => rfl)
  | edge b i r j =>
    apply iff_congr _ Iff.rfl
    change l.loc.rel (old r) (l.loc.name i) (l.loc.name j) ↔ _
    rw [← e.actual,← e.actual]
    exact e.rel r h f.point _ _
  | datum b i p a =>
    apply iff_congr _ Iff.rfl
    change l.loc.row (l.loc.name i) p (d.literal a) ↔ _
    rw [← e.actual,e.rows]

end ModalDL.Direct.Surface
