import ModalDL.Stack.Tiles

namespace ModalDL.Stack.Machine
variable {m : Machine} {w : List Bool} {n : Nat}
    {u : Nat → Nat → m.Tile} (h : m.palette.Fits w (n+1) u)

abbrev choice (u : Nat → Nat → m.Tile) (j : Nat) := (u 0 j).tick.action
include h

theorem row {i j} (hi : i ≤ n) (hj : j ≤ n) : (u i j).tick=(u 0 j).tick := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (h.across i j (by omega) (by omega)).1.symm.trans (ih (by omega))

/-- Only positions within this triangular region can affect a top
symbol read during the run. In particular the missing right neighbour
of the last column cannot certify a spurious accepting transition. -/
theorem cone (i j) (e : i+j ≤ n) :
    (u i j).now = m.read (m.history w (choice u) j) i := by
  induction j generalizing i with
  | zero => exact (h.top i (by omega)).2.trans (m.loaded w i).symm
  | succ j ih =>
    have s : u i j = m.window (m.history w (choice u) j) (u 0 j).tick i := by
      have k := row h (i:=i) (j:=j) (by omega) (by omega)
      have l := ih i (by omega)
      have r := (h.across i j (by omega) (by omega)).2.2.trans (ih (i+1) (by omega))
      have p : (u i j).prev=m.prior (m.history w (choice u) j) i := by
        cases i with
        | zero => exact (h.left j (by omega)).1
        | succ i =>
          exact (h.across i j (by omega) (by omega)).2.1.symm.trans
            (congrArg some (ih i (by omega)))
      unfold window
      rw [← k,← p,← l,← r]
    rw [← (h.down i j (by omega) (by omega)).2,s,update_cell]
    rfl

theorem execute : m.Accepts w n := by
  refine ⟨fun j => (u 0 j).tick.state,choice u,(h.top 0 (by omega)).1,
    h.bottom 0 (by omega),?_⟩
  intro j e
  change m.valid (u 0 j).tick.state _ _ (u 0 (j+1)).tick.state
  rw [← cone h 0 j (by omega),← (h.down 0 j (by omega) (by omega)).1]
  exact (h.left j (by omega)).2

omit h in
theorem tiling (m : Machine) (w n) :
    Nonempty (Grid.Tiling m.palette.tiles w (n+1)) ↔ m.Accepts w n :=
  m.palette.equivalent.trans ⟨fun ⟨_,k⟩ => execute k,m.make⟩

end ModalDL.Stack.Machine
