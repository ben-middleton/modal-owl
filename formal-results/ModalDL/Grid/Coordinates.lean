import ModalDL.Grid.Strip

namespace ModalDL.Grid.Site.Shape
variable {g : Site} {a : Nat} (h : g.Shape a)

theorem advance_cell {x y i j d} (c : h.Cell x i j)
    (e : g.move d (h.spot x a) y) (s : g.label .start y) :
    h.Cell y (advance d false i) (advance d true j) := by
  refine ⟨s,?_⟩
  intro t k hk
  have p := h.aligned e hk
  rw [new_coord,advance]
  by_cases q : t = d
  · subst t
    rw [(h.axis d).incr _ _ p,c.2 d k hk,h.carrying c d k hk,if_pos rfl,add_one]
  · rw [if_neg q]
    have z : (!t) = d := by cases t <;> cases d <;> simp_all
    exact ((h.axis t).copy _ _ (z.symm ▸ p)).trans (c.2 t k hk)

theorem next_cell (d x i j) (c : h.Cell x i j) (l : coord d i j+1 < side a) :
    ∃ y, h.Edge d x y ∧ h.Cell y (advance d false i) (advance d true j) := by
  have k := h.maxed c d (by omega)
  obtain ⟨y,q,s⟩ := (h.axis d).step _ (h.last c.1) (fun u => Nat.ne_of_lt l (k.mp u))
  exact ⟨y,⟨c.1,q⟩,h.advance_cell c q s⟩

theorem merge (d x y z) (p : h.Edge d x z) (q : h.Edge d y z) : x=y :=
  h.recover p.1 (Nat.le_refl a) ((h.axis d).back z _ _ p.2 q.2)

theorem anchored {x i j} (p : h.Cell x i j) (u : i+1=side a) (v : j+1=side a) :
    h.spot x a = g.anchor :=
  h.anchor _ (h.last p.1)
    ((h.maxed p false (show i < side a by omega)).mpr u)
    ((h.maxed p true (show j < side a by omega)).mpr v)

def square (start : ∃ x, g.truth .goal x) : Square g.X (side a) where
  Cell := h.Cell
  Edge := h.Edge
  origin := by
    obtain ⟨x,p⟩ := start
    exact ⟨x,h.zero_cell p.1 p.2⟩
  step := h.next_cell
  merge := h.merge
  corner := fun _ _ _ _ p q u v =>
    h.recover p.1 (Nat.le_refl a) ((h.anchored p u v).trans (h.anchored q u v).symm)

end ModalDL.Grid.Site.Shape
