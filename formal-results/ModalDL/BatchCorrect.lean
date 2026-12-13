import ModalDL.Gates

namespace ModalDL.Lower.Batch
open DL
variable (b : Batch) (d : DataMap) {X : Type}

theorem assemble (g : b.valid) (x : X) (on : Fin b.count → Prop)
    (cell : ∀ i, Piece (b.item i).sig X)
    (solves : ∀ i, on i → (b.item i).Solution ((cell i).full x))
    (silence : ∀ i, ¬on i → ∀ r a y, ¬(cell i).edge r a y) :
    Valid b.ontology.input (one (b.join x on cell d)) := by
  let f := one (b.join x on cell d)
  refine ⟨?_,by simp [Required,ontology]⟩
  rintro ⟨⟩
  apply (b.block_iff ..).mpr
  intro i
  have e : b.read f () i = (cell i).full x := b.restrict_join x on cell d i
  have live (h : b.active f () i) : on i := by
    obtain ⟨y,z⟩ := h
    exact (b.joined_G x on cell d i y).mp z
  have holds (a : on i) : (b.item i).Solution (b.read f () i) := by
    rw [e]; exact solves i a
  refine ⟨?_,fun h y => (b.joined_G x on cell d i y).mpr (live h),?_,
    fun h => holds (live h)⟩
  · intro r hr
    by_cases a : on i
    · exact (holds a).roles r hr
    · obtain ⟨_,good⟩ := g i
      exact off _ (by rw [e]; exact silence i a) (good.ordinary r hr)
  · intro y
    exact (b.joined_H x on cell d i y).trans (not_congr (b.joined_G x on cell d i y).symm)

theorem consistent (g : b.valid) : b.ontology.consistent d := by
  let cell := fun i => empty (b.item i).sig ()
  exact ⟨_,b.assemble d g () (fun _ => False) cell
    (fun _ h => h.elim) (fun _ _ _ _ _ => id)⟩

theorem activate (g : b.valid) (i) (p : (b.item i).positive) :
    ∃ f : Frame b.sig d, Valid b.ontology.input f ∧ b.active f f.point i := by
  obtain ⟨l,h⟩ := p
  obtain ⟨x⟩ := l.inhabited
  let base : Piece (b.item i).sig l.Obj := ⟨l.name,l.atom,l.edge⟩
  let cell (j : Fin b.count) : Piece (b.item j).sig l.Obj :=
    if e : i = j then e ▸ base else empty _ x
  have z := b.assemble d g x (fun j => i = j) cell
    (by
      intro j e
      subst j
      simp only [cell,dif_pos rfl]
      exact h)
    (by
      intro j e
      simp only [cell,dif_neg e]
      exact fun _ _ _ => id)
  exact ⟨_,z,x,(b.joined_G x (fun j => i = j) cell d i x).mpr rfl⟩

theorem query_sat (g : b.valid) (i) :
    b.ontology.satisfiable d (b.G i) ↔ (b.item i).positive := by
  constructor
  · rintro ⟨f,h,z⟩
    exact b.active_positive f _ h _ z
  · exact b.activate d g i

theorem query_sub (g : b.valid) (i) :
    ¬b.ontology.subclass d (b.G i) (b.H i) ↔ (b.item i).positive := by
  constructor
  · intro n
    simp only [Ontology.subclass,Classical.not_forall,Classical.not_imp] at n
    obtain ⟨f,h,w,x,hx,_⟩ := n
    exact b.active_positive f w h i ⟨x,hx⟩
  · intro p e
    obtain ⟨f,h,x,hx⟩ := b.activate d g i p
    exact (((b.block_iff f _).mp (h.1 f.point) i).neg x).mp (e f h _ x hx) hx

theorem query_instance (g : b.valid) (i) :
    ¬b.ontology.instanceOf d b.ask (b.H i) ↔ (b.item i).positive := by
  constructor
  · intro n
    simp only [Ontology.instanceOf,Classical.not_forall,Classical.not_imp] at n
    obtain ⟨f,h,n⟩ := n
    have z := (b.block_iff f _).mp (h.1 f.point) i
    exact b.active_positive f _ h i ⟨_,Classical.byContradiction (fun a =>
      n ((z.neg ((f.loc f.point).rigid b.ask)).mpr a))⟩
  · intro p e
    obtain ⟨f,h,g⟩ := b.activate d g i p
    have z := (b.block_iff f _).mp (h.1 f.point) i
    exact (z.neg _).mp (e f h) (z.whole g _)

theorem query_consistent (g : b.valid) (i) :
    (b.force i).consistent d ↔ (b.item i).positive := by
  rw [← Ontology.consistency_test]
  change Holds (b.ontology.actual (.conj (.nom (.inl b.ask)) (b.G i))) d ↔ _
  rw [Ontology.satisfiability_test]
  constructor
  · rintro ⟨f,h,x,_,p⟩
    exact b.active_positive f _ h i ⟨x,p⟩
  · intro p
    obtain ⟨f,h,a⟩ := b.activate d g i p
    exact ⟨f,h,_,rfl,((b.block_iff f _).mp (h.1 f.point) i).whole a _⟩

end ModalDL.Lower.Batch
