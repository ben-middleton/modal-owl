import ModalDL.Grid.Colours

namespace ModalDL.Grid
variable {g : Site} {a : Nat} {t : Tiles} {w : List Bool}

namespace Site
structure Board (g : Site) (a : Nat) (t : Tiles) (w : List Bool) : Prop where
  h : g.Shape a
  f : g.Frame a t
  u : g.Initial a w
  p : ∃ x, g.truth .goal x

namespace Board
variable (b : g.Board a t w)

noncomputable def pos (i j) := (b.h.square b.p).select i j

theorem valid {i j} (hi : i < side a) (hj : j < side a) : b.h.Cell (b.pos i j) i j :=
  (b.h.square b.p).cell hi hj

theorem zero : g.starts (b.pos 0 0) := by
  obtain ⟨x,h⟩ := b.p
  have e : b.pos 0 0 = x := (b.h.square b.p).unique (side_pos a) (side_pos a)
    (b.valid (side_pos a) (side_pos a)) (b.h.zero_cell h.1 h.2)
  rw [e]; exact h

theorem right {i j} (hi : i+1 < side a) (hj : j < side a) :
    b.h.Edge false (b.pos i j) (b.pos (i+1) j) :=
  (b.h.square b.p).horizontal hi hj

theorem down {i j} (hi : i < side a) (hj : j+1 < side a) :
    b.h.Edge true (b.pos i j) (b.pos i (j+1)) :=
  (b.h.square b.p).vertical hi hj

theorem west {j} (hj : j < side a) : g.label .west (b.pos 0 j) := by
  induction j with
  | zero => exact b.f.first _ b.zero
  | succ j ih =>
    exact b.f.down _ (ih (by omega)) _ (b.h.line _ a) _ (b.down (side_pos a) hj).2

theorem index {i} (hi : i < side a) (len : i ≤ w.length) : g.label (.index i) (b.pos i 0) := by
  induction i with
  | zero => exact b.u.first _ b.zero
  | succ i ih =>
    exact b.u.next ⟨i,len⟩ _ (ih (by omega) (by omega)) _ (b.h.line _ a) _
      (b.right hi (side_pos a)).2

theorem rest {i} (hi : i < side a) (len : w.length ≤ i) : g.label .blank (b.pos i 0) := by
  induction len with
  | refl => exact b.u.empty _ (b.index hi (Nat.le_refl _))
  | step _ ih =>
    exact b.u.rest _ (ih (by omega)) _ (b.h.line _ a) _ (b.right hi (side_pos a)).2

def good (i j c : Nat) := c ∈ t.palette ∧ g.label (.tile c) (b.pos i j)

theorem painted (i j : Nat) (hi : i < side a) (hj : j < side a) : ∃ c, b.good i j c :=
  b.f.choose _ (b.valid hi hj).1

noncomputable def colour (i j : Nat) :=
  if h : i < side a ∧ j < side a then (b.painted i j h.1 h.2).choose else 0

theorem selected {i j} (hi : i < side a) (hj : j < side a) : b.good i j (b.colour i j) := by
  rw [colour,dif_pos ⟨hi,hj⟩]
  exact (b.painted i j hi hj).choose_spec

theorem known {i j} (hi : i < side a) (hj : j < side a) :
    g.label (.tile (b.colour i j)) (b.h.spot (b.pos i j) a) :=
  (b.f.paint _ (b.selected hi hj).1).endMark _ (b.valid hi hj).1
    (b.selected hi hj).2 _ (b.h.line _ a)

theorem follows {i j u v d} (hi : i < side a) (hj : j < side a)
    (hu : u < side a) (hv : v < side a) (e : b.h.Edge d (b.pos i j) (b.pos u v)) :
    b.colour u v ∈ t.next d (b.colour i j) :=
  (b.f.paint _ (b.selected hi hj).1).next d _ (b.h.last e.1) (b.known hi hj) _ e.2 _
    (b.selected hu hv).1 (b.selected hu hv).2

noncomputable def read : Tiling t w (side a) where
  paint := b.colour
  valid := fun _ _ hi hj => (b.selected hi hj).1
  horizontal := fun _ _ hi hj => b.follows (by omega) hj hi hj (b.right hi hj)
  vertical := fun _ _ hi hj => b.follows hi (by omega) hi hj (b.down hi hj)
  initial := by
    intro i hi v e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
    have q := b.u.set ⟨i,l⟩ _ (b.index hi (by omega))
    have z := b.selected hi (side_pos a)
    exact b.f.input _ _ q _ z.1 z.2
  rest := fun _ hi len => b.f.blank _ (b.rest hi len) _
    (b.selected hi (side_pos a)).1 (b.selected hi (side_pos a)).2
  left := fun _ hj => b.f.left _ (b.west hj) _
    (b.selected (side_pos a) hj).1 (b.selected (side_pos a) hj).2
  right := by
    intro i j e hj
    have hi : i < side a := by omega
    have c := b.valid hi hj
    exact b.f.right _ (b.h.last c.1) ((b.h.maxed c false hi).mpr e) _
      (b.selected hi hj).1 (b.known hi hj)
  bottom := by
    intro i j hi e
    have hj : j < side a := by omega
    have c := b.valid hi hj
    exact b.f.bottom _ (b.h.last c.1) ((b.h.maxed c true hj).mpr e) _
      (b.selected hi hj).1 (b.known hi hj)

end Board
end Site

theorem extract (g : Site) (h : g.accepts a (rules t w)) (z : ∃ x, g.truth .goal x) :
    Nonempty (Tiling t w (side a)) := by
  obtain ⟨⟨p,q⟩,u⟩ := g.rules_iff.mp h
  exact ⟨(Site.Board.mk p q u z).read⟩

end ModalDL.Grid
