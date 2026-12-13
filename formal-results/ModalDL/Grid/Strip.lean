import ModalDL.Grid.Rules

/-! Read a block by consistently choosing one internal successor.
The chosen end is live. No prefix can already have entered the sink.
Backwards functionality holds for the whole block. -/
namespace ModalDL.Grid.Site.Shape
variable {g : Site} {a : Nat} (h : g.Shape a)

noncomputable def spot (x : g.X) : Nat → g.X
  | 0 => x
  | i+1 => (h.more (spot x i)).choose

@[simp] theorem begin_at (x) : h.spot x 0 = x := rfl

theorem track (x i) : g.track (h.spot x i) (h.spot x (i+1)) :=
  (h.more _).choose_spec

theorem interval (x i k) : Line g.track k (h.spot x i) (h.spot x (i+k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line_end]
    exact ⟨_,ih,h.track x (i+k)⟩

theorem line (x n) : Line g.track n x (h.spot x n) := by
  simpa only [begin_at,Nat.zero_add] using h.interval x 0 n

theorem last {x} (e : g.label .start x) : g.label .finish (h.spot x a) :=
  h.finish x e _ (h.line x a)

include h in
theorem backwards {n x y} (e : Line g.track n x y) (l : g.live y) : g.live x := by
  induction n generalizing y with
  | zero =>
    change x = y at e
    exact e.symm ▸ l
  | succ n ih =>
    obtain ⟨z,p,q⟩ := (line_end ..).mp e
    exact ih p (fun k => l (h.sink z k _ q))

theorem live_at {x i} (e : g.label .start x) (k : i ≤ a) : g.live (h.spot x i) := by
  have p := h.interval x i (a-i)
  rw [Nat.add_sub_of_le k] at p
  exact h.backwards p (h.alive _ (h.last e))

theorem recover {x y} (e : g.label .start x) {i} (k : i ≤ a)
    (b : h.spot x i = h.spot y i) : x = y := by
  induction i with
  | zero => exact b
  | succ i ih =>
    exact ih (by omega) (h.back _ (h.live_at e k) _ _ (h.track x i) (b.symm ▸ h.track y i))

theorem from_zero {x} (e : g.label .origin x) (i) : g.label .origin (h.spot x i) := by
  induction i with
  | zero => exact e
  | succ i ih => exact h.origin _ ih _ (h.track x i)

theorem aligned {x y d} (e : g.move d (h.spot x a) y) {i} (k : i ≤ a) :
    Across g.track (g.move d) a (h.spot x i) (h.spot y i) := by
  have p := h.interval x i (a-i)
  rw [Nat.add_sub_of_le k] at p
  exact ⟨a-i,i,_,_,by omega,p,e,h.line y i⟩

def Cell (x : g.X) (i j : Nat) :=
  g.label .start x ∧ ∀ d k, k ≤ a →
    (g.label (.digit d) (h.spot x k) ↔ bit (coord d i j) k)

def Edge (d : Bool) (x y : g.X) := g.label .start x ∧ g.move d (h.spot x a) y

theorem zero_cell {x} (s : g.label .start x) (e : g.label .origin x) : h.Cell x 0 0 := by
  refine ⟨s,fun d k _ => ?_⟩
  have n := (h.axis d).zero _ (h.from_zero e k)
  cases d <;> simp [coord,n]

theorem carrying {x i j} (c : h.Cell x i j) (d k) (hk : k ≤ a) :
    g.label (.carryIn d) (h.spot x k) ↔ carry (coord d i j) k := by
  induction k with
  | zero =>
    simp only [begin_at,carry_zero,iff_true]
    exact (h.axis d).first _ c.1
  | succ k ih =>
    rw [(h.axis d).carry _ _ (h.track x k) (h.live_at c.1 hk),atEnd,carry_step,
      ih (by omega),c.2 d k (by omega),and_comm]

theorem top_bit {x i j} (c : h.Cell x i j) (d) :
    g.atEnd d (h.spot x a) ↔ carry (coord d i j) (a+1) := by
  rw [atEnd,c.2 d a (Nat.le_refl _),h.carrying c d a (Nat.le_refl _),carry_step,and_comm]

theorem maxed {x i j} (c : h.Cell x i j) (d) (k : coord d i j < side a) :
    g.atEnd d (h.spot x a) ↔ coord d i j + 1 = side a :=
  (h.top_bit c d).trans (full k)

end ModalDL.Grid.Site.Shape
