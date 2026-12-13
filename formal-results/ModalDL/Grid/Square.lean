import ModalDL.Time.Problems

/-!
An inverse-functional square. Local successors need not be functions.
All paths to the upper right corner meet at a single nominal.
Backward induction then gives uniqueness at every coordinate, and
forward induction gives existence. The property applies to arbitrary
domains, even when the ambient model is infinite.
-/
namespace ModalDL.Grid

/-- A fixed finite set of colours, allowed neighbours and boundary
conditions. The input bits select the first cells of the first row. -/
structure Tiles where
  palette : List Nat
  next : Bool → Nat → List Nat
  first : Bool → List Nat
  blank : List Nat
  west : List Nat
  east : List Nat
  south : List Nat

structure Tiling (t : Tiles) (w : List Bool) (N : Nat) where
  paint : Nat → Nat → Nat
  valid : ∀ i j, i < N → j < N → paint i j ∈ t.palette
  horizontal : ∀ i j, i+1 < N → j < N → paint (i+1) j ∈ t.next false (paint i j)
  vertical : ∀ i j, i < N → j+1 < N → paint i (j+1) ∈ t.next true (paint i j)
  initial : ∀ i, i < N → ∀ b, w[i]? = some b → paint i 0 ∈ t.first b
  rest : ∀ i, i < N → w.length ≤ i → paint i 0 ∈ t.blank
  left : ∀ j, j < N → paint 0 j ∈ t.west
  right : ∀ i j, i+1 = N → j < N → paint i j ∈ t.east
  bottom : ∀ i j, i < N → j+1 = N → paint i j ∈ t.south

def coord (d : Bool) (i j : Nat) := if d then j else i
def advance (d a : Bool) (i : Nat) := if a = d then i+1 else i

structure Square (X : Type) (N : Nat) where
  Cell : X → Nat → Nat → Prop
  Edge : Bool → X → X → Prop
  origin : ∃ x, Cell x 0 0
  step : ∀ d x i j, Cell x i j → coord d i j + 1 < N →
    ∃ y, Edge d x y ∧ Cell y (advance d false i) (advance d true j)
  merge : ∀ d x y z, Edge d x z → Edge d y z → x = y
  corner : ∀ x y i j, Cell x i j → Cell y i j → i+1 = N → j+1 = N → x = y

namespace Square
variable {X : Type} {N : Nat} (g : Square X N)

theorem across (j) (z : ∃ x, g.Cell x 0 j) (i) (hi : i < N) :
    ∃ x, g.Cell x i j := by
  induction i with
  | zero => exact z
  | succ i ih =>
    obtain ⟨x,h⟩ := ih (by omega)
    obtain ⟨y,_,k⟩ := g.step false x i j h hi
    exact ⟨y,k⟩

theorem exists_at (i j) (hi : i < N) (hj : j < N) : ∃ x, g.Cell x i j := by
  apply g.across j _ _ hi
  clear hi i
  induction j with
  | zero => exact g.origin
  | succ j ih =>
    obtain ⟨x,h⟩ := ih (by omega)
    obtain ⟨y,_,k⟩ := g.step true x 0 j h hj
    exact ⟨y,k⟩

theorem unique {x y i j} (hi : i < N) (hj : j < N) (a : g.Cell x i j) (b : g.Cell y i j) :
    x = y := by
  suffices h : ∀ k i j x y, N-i+(N-j) ≤ k → i < N → j < N →
      g.Cell x i j → g.Cell y i j → x = y from h _ i j x y (Nat.le_refl _) hi hj a b
  clear a b hi hj x y i j
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i j x y e hi hj a b
    by_cases l : i+1 < N
    · obtain ⟨u,p,c⟩ := g.step false x i j a l
      obtain ⟨v,q,d⟩ := g.step false y i j b l
      have := ih (i+1) j u v (by omega) l hj c d
      exact g.merge _ _ _ _ p (this.symm ▸ q)
    by_cases l' : j+1 < N
    · obtain ⟨u,p,c⟩ := g.step true x i j a l'
      obtain ⟨v,q,d⟩ := g.step true y i j b l'
      have := ih i (j+1) u v (by omega) hi l' c d
      exact g.merge _ _ _ _ p (this.symm ▸ q)
    exact g.corner _ _ _ _ a b (by omega) (by omega)

noncomputable def select (i j : Nat) :=
  if h : i < N ∧ j < N then (g.exists_at i j h.1 h.2).choose else g.origin.choose

theorem cell {i j} (hi : i < N) (hj : j < N) : g.Cell (g.select i j) i j := by
  rw [select,dif_pos ⟨hi,hj⟩]
  exact (g.exists_at i j hi hj).choose_spec

theorem horizontal {i j} (hi : i+1 < N) (hj : j < N) :
    g.Edge false (g.select i j) (g.select (i+1) j) := by
  obtain ⟨x,e,c⟩ := g.step false _ i j (g.cell (by omega) hj) hi
  rw [← g.unique hi hj c (g.cell hi hj)]
  exact e

theorem vertical {i j} (hi : i < N) (hj : j+1 < N) :
    g.Edge true (g.select i j) (g.select i (j+1)) := by
  obtain ⟨x,e,c⟩ := g.step true _ i j (g.cell hi (by omega)) hj
  rw [← g.unique hi hj c (g.cell hi hj)]
  exact e

end Square
end ModalDL.Grid
