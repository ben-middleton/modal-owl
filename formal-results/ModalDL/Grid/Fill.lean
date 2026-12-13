import ModalDL.Grid.Write

namespace ModalDL.Grid
open Point
variable {a : Nat} {t : Tiles} {w : List Bool}

namespace Tiling
variable (b : Tiling t w (side a))

theorem permitted {p : Point a} {cs} (h : b.paint p.i p.j ∈ cs) :
    b.site.allowed t cs (some p) := by
  intro c _ e
  change b.paint p.i p.j=c at e
  exact e ▸ h

theorem paint_correct (c) : b.site.Paint a t c := by
  constructor
  · rintro (_|p) e h y l
    · simp [site] at e
    obtain ⟨q,rfl,i,j,_⟩ := arrive (p:=p) e l
    change b.paint q.i q.j=c
    rw [i,j]; exact h
  · rintro d (_|p) e h (_|q) u <;> try contradiction
    change b.paint p.i p.j=c at h
    obtain ⟨_,_,i,j⟩ := (show p.k=a ∧ q.k=0 ∧ neighbour d p q from u)
    have l := q.hi
    have r := q.hj
    apply b.permitted
    rw [← h]
    cases d <;> simp [advance] at i j <;> rw [i,j]
    · exact b.horizontal _ _ (by omega) p.hj
    · exact b.vertical _ _ p.hi (by omega)

theorem transfer {d l r}
    (no : ¬b.site.label l none)
    (step : ∀ p q : Point a, b.mark p l → p.k=0 → q.k=0 → neighbour d p q → b.mark q r)
    (start : ∀ p : Point a, b.mark p l → p.k=0) : b.site.transmit a l d r := by
  rintro (_|p) h y e z u
  · contradiction
  have k := start p h
  obtain ⟨q,rfl,i,j,_⟩ := arrive k e
  cases z with
  | none => contradiction
  | some z =>
    obtain ⟨_,m,n⟩ := (show q.k=a ∧ z.k=0 ∧ neighbour d q z from u)
    exact step p z h k m (by simpa only [neighbour,i,j] using n)

theorem frame : b.site.Frame a t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun c _ => b.paint_correct c⟩
  · rintro (_|p) h
    · simp [site] at h
    exact ⟨_,b.valid p.i p.j p.hi p.hj,rfl⟩
  · rintro (_|p) h
    · simp [Site.starts,site] at h
    exact ⟨h.2.1,h.1⟩
  · refine b.transfer (by simp [site]) ?_ (fun _ h => h.2)
    exact fun _ _ h _ k e => ⟨e.1.trans h.1,k⟩
  · rintro (_|p) h
    · simp [site] at h
    apply b.permitted
    rw [show p.i=0 from h.1]
    exact b.left _ p.hj
  · rintro (_|p) h k
    · simp [site] at h
    exact b.permitted (b.right p.i p.j ((b.max_iff p h false).mp k) p.hj)
  · rintro (_|p) h k
    · simp [site] at h
    exact b.permitted (b.bottom p.i p.j p.hi ((b.max_iff p h true).mp k))
  · rintro u (_|p) h
    · simp [site] at h
    apply b.permitted
    rw [show p.j=0 from h.2.1]
    exact b.initial _ p.hi _ h.1
  · rintro (_|p) h
    · simp [site] at h
    apply b.permitted
    rw [show p.j=0 from h.2.1]
    exact b.rest _ p.hi h.1

theorem initial_correct : b.site.Initial a w := by
  constructor
  · rintro (_|p) h
    · simp [Site.starts,site] at h
    exact ⟨h.2.1,h.2.2,h.1⟩
  · rintro (_|p) h
    · simp [site] at h
    exact ⟨Nat.le_of_eq h.1.symm,h.2⟩
  · refine b.transfer (by simp [site]) ?_ (fun _ h => h.2.2)
    intro p q h _ k e
    have l : w.length ≤ p.i := h.1
    have : q.i=p.i+1 := e.1
    exact ⟨by omega,e.2.trans h.2.1,k⟩
  · rintro i (_|p) h
    · simp [site] at h
    refine ⟨?_,h.2⟩
    rw [show p.i=i.val from h.1,List.getElem?_eq_getElem i.isLt]
    rfl
  · intro i
    refine b.transfer (by simp [site]) ?_ (fun _ h => h.2.2)
    exact fun p q h _ k e => ⟨e.1.trans (congrArg Nat.succ h.1),e.2.trans h.2.1,k⟩

theorem all_rules : b.site.accepts a (rules t w) :=
  b.site.rules_iff.mpr ⟨⟨b.geom,b.frame⟩,b.initial_correct⟩

end Tiling

theorem grid_iff :
    Nonempty (Tiling t w (side a)) ↔ ∃ g : Site, g.accepts a (rules t w) ∧ ∃ x, g.truth .goal x :=
  ⟨fun ⟨b⟩ => ⟨b.site,b.all_rules,b.begin_site⟩,fun ⟨g,h,z⟩ => extract g h z⟩

end ModalDL.Grid
