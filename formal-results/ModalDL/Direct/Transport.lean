import ModalDL.Direct.Expressions

namespace ModalDL.Direct.Surface
open DL OWL

/-- Equality and disjointness lists retain their positions, including
repeated equal entries. -/
theorem pairwise {A B W : Type} (xs : List A) (u : A → B)
    {P : B → B → Prop} {Q : W → A → A → Prop}
    (h : ∀ a ∈ xs, ∀ b ∈ xs, P (u a) (u b) ↔ ∀ w, Q w a b) :
    (xs.map u).Pairwise P ↔ ∀ w, xs.Pairwise (Q w) := by
  rw [List.pairwise_map]
  simp only [List.pairwise_iff_getElem]
  constructor
  · exact fun z w i j hi hj lt => (h _ (List.getElem_mem hi) _ (List.getElem_mem hj)).mp
      (z _ _ hi hj lt) w
  · exact fun z i j hi hj lt => (h _ (List.getElem_mem hi) _ (List.getElem_mem hj)).mpr
      (fun w => z w _ _ hi hj lt)

variable {s : Sig} {d : Directory} {f : Frame s d.map} {l : Model s d.map} (e : Span f l)

theorem each {P : l.loc.Obj → Prop} {Q : ∀ w, (f.loc w).Obj → Prop}
    (h : ∀ w x, P (e.put w x) ↔ Q w x) : (∀ x, P x) ↔ ∀ w x, Q w x := by
  constructor
  · exact fun b w x => (h w x).mp (b _)
  · intro b y
    obtain ⟨w,x,rfl⟩ := e.all y
    exact (h w x).mpr (b w x)

theorem edges (r : Role s) (g : r ≠ .top)
    {P : l.loc.Obj → l.loc.Obj → Prop} {Q : ∀ w, (f.loc w).Obj → (f.loc w).Obj → Prop}
    (h : ∀ w x y, P (e.put w x) (e.put w y) ↔ Q w x y) :
    (∀ x y, l.loc.rel (old r) x y → P x y) ↔ ∀ w x y, (f.loc w).rel r x y → Q w x y := by
  apply each e
  intro w x
  constructor
  · exact fun b y k => (h w x y).mp (b _ ((e.rel r g ..).mpr k))
  · intro b y k
    obtain ⟨z,rfl⟩ := e.inside r g w x y k
    exact (h w x z).mpr (b _ ((e.rel r g ..).mp k))

theorem old_inv (r : Role s) : old r.inv = (old r).inv := by cases r <;> rfl

theorem inverse_ok (r : Role s) (g : r ≠ .top) : r.inv ≠ .top := by
  cases r <;> simp_all [Role.inv]

include e

theorem functional (r : Role s) (g : r ≠ .top) :
    Functional (l.loc.rel (old r)) ↔ ∀ w, Functional ((f.loc w).rel r) := by
  constructor
  · exact fun h w x y z a b => e.inj w _ _
      (h _ _ _ ((e.rel r g ..).mpr a) ((e.rel r g ..).mpr b))
  · intro h x y z a b
    obtain ⟨w,x,rfl⟩ := e.all x
    obtain ⟨y,rfl⟩ := e.inside r g w x y a
    obtain ⟨z,rfl⟩ := e.inside r g w x z b
    exact congrArg _ (h w x y z ((e.rel r g ..).mp a) ((e.rel r g ..).mp b))

theorem same (r t : Role s) (g : r ≠ .top) (k : t ≠ .top) :
    (∀ x y, l.loc.rel (old r) x y ↔ l.loc.rel (old t) x y) ↔
     ∀ w x y, (f.loc w).rel r x y ↔ (f.loc w).rel t x y := by
  constructor
  · exact fun h w x y => (e.rel r g w x y).symm.trans ((h _ _).trans (e.rel t k w x y))
  · intro h x y
    constructor
    · intro a
      obtain ⟨w,x,rfl⟩ := e.all x
      obtain ⟨z,rfl⟩ := e.inside r g w x y a
      exact (e.rel t k ..).mpr ((h w x z).mp ((e.rel r g ..).mp a))
    · intro a
      obtain ⟨w,x,rfl⟩ := e.all x
      obtain ⟨z,rfl⟩ := e.inside t k w x y a
      exact (e.rel r g ..).mpr ((h w x z).mpr ((e.rel t k ..).mp a))

theorem transitive (r : Role s) (g : r ≠ .top) :
    (∀ x y z, l.loc.rel (old r) x y → l.loc.rel (old r) y z → l.loc.rel (old r) x z) ↔
    ∀ w x y z, (f.loc w).rel r x y → (f.loc w).rel r y z → (f.loc w).rel r x z := by
  constructor
  · exact fun h w x y z a b => (e.rel r g ..).mp
      (h _ _ _ ((e.rel r g ..).mpr a) ((e.rel r g ..).mpr b))
  · intro h x y z a b
    obtain ⟨w,x,rfl⟩ := e.all x
    obtain ⟨y,rfl⟩ := e.inside r g w x y a
    obtain ⟨z,rfl⟩ := e.inside r g w y z b
    exact (e.rel r g ..).mpr (h w x y z ((e.rel r g ..).mp a) ((e.rel r g ..).mp b))

theorem named (w : f.World) (a b : Fin s.names) :
    l.loc.rigid a = l.loc.rigid b ↔ (f.loc w).rigid a = (f.loc w).rigid b := by
  have q : e.put f.point ((f.loc f.point).rigid a) = e.put f.point ((f.loc f.point).rigid b) ↔
      (f.loc f.point).rigid a = (f.loc f.point).rigid b :=
    ⟨e.inj _ _ _,congrArg _⟩
  simp only [Local.rigid,e.actual] at q
  exact q.trans (S5.rigid f b (f.rigid f.point w a))

theorem rigidPairs (xs : List (Fin s.names)) (p : Prop → Prop) :
    xs.Pairwise (fun a b => p (l.loc.rigid a=l.loc.rigid b)) ↔
    ∀ w, xs.Pairwise (fun a b => p ((f.loc w).rigid a=(f.loc w).rigid b)) := by
  have h (w : f.World) :
      (fun a b => p (l.loc.rigid a=l.loc.rigid b)) =
      (fun a b => p ((f.loc w).rigid a=(f.loc w).rigid b)) :=
    funext fun a => funext fun b => congrArg p (propext (named e w a b))
  exact ⟨fun u w => (h w) ▸ u,fun u => (h f.point).symm ▸ u f.point⟩

end ModalDL.Direct.Surface
