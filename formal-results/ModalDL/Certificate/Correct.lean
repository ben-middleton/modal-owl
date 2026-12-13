import ModalDL.Certificate.Interpret

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {S : Node s m → Prop} {d : DataMap}

namespace Scene
variable (l : Scene t b d)

theorem sat (g : Admissible t S) (h : b.correct (target t)) : l.interpretation.sat t := by
  intro a e
  cases a with
  | sub c f =>
    intro x i
    have p := (l.truth g h c (root e (by simp [roots])) x).mpr i
    exact (l.truth g h f (root e (by simp [roots])) x).mp ((l.ok x).laws _ e p)
  | nonempty c =>
    obtain ⟨x,p⟩ := l.exists_obj _ ⟨_,.inr e,rfl⟩
    exact ⟨x,(l.truth g h c (root e (by simp [roots])) x).mp p⟩
  | incl w r => exact (l.real h).incl (d:=d) _ _ _ e
  | func r =>
    apply (function_iff ..).mpr
    intro x i
    exact (l.ok x).laws _ e ((l.truth g h _ (root e (by simp [roots])) x).mpr i)
  | apart r u =>
    intro x y a c
    have z := g.uses _ e
    have w := (l.simple g h (r:=r) z.1 x y).mpr a
    have v := (l.simple g h (r:=u) z.2 x y).mpr c
    rcases w with k|⟨f,k,p⟩
    · exact g.top (k ▸ z.1)
    exact (permitted k).apart _ e p ((explicit k _).mp v)
  | dsub p q | dapart p q | drange p q =>
    intro x
    have k := (l.ok x).data.choose_spec.1 _ e
    simp only [dataAx,l.data] at k
    exact k

end Scene

theorem recover (g : OrdinaryProfile t) (h : b.correct (target t)) {z}
    (k : (system t b d).Accept z) : Consistent d t := by
  obtain ⟨S,u⟩ := g
  exact ⟨_,Scene.sat k.model u h⟩

def smallTable (t : Theory s m) (b : Bank (Node s m)) (d : DataMap)
    (z : (system t b d).Table) :=
  let n := System.colCount (colours t b).length (degree t)
  let a := (pairs s m).length
  z.length ≤ records n a (degree t) ∧ Sheet.short z (bits n a (degree t)) ∧
    ∀ w ∈ z, w.1.src.raw ∈ colours t b ∧ ∀ j ∈ w.1.list, j.edge ∈ pairs s m ∧ j.dest.raw ∈ colours t b

/-- The certificate does not assume the input theory has a finite
model. Every infinite multiplicity is represented by one tag. -/
theorem correct (d : DataMap) (g : OrdinaryProfile t) (h : b.correct (target t)) :
    Consistent d t ↔ ∃ z, (system t b d).Accept z ∧ smallTable t b d z := by
  constructor
  · rintro ⟨l,p⟩
    exact extract g.choose_spec.symmetry p h
  · exact fun ⟨_,p,_⟩ => recover g h p

end ModalDL.Certificate
