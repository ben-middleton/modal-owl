import ModalDL.Grid.Square
import ModalDL.Stack.Machine

namespace ModalDL.Stack
open Grid Finite
noncomputable section

structure Palette (A : Type) where
  walk : A → A → Prop
  step : A → A → Prop
  load : Option Bool → A → Prop
  west : A → Prop
  endRow : A → Prop

namespace Palette
variable {A : Type} [Finite A] [Nonempty A] (P : Palette A) {w : List Bool} {N : Nat}

def read (n : Nat) : A := ((all A)[n]?).getD Classical.ofNonempty
@[simp] theorem decode (x : A) : read (number x) = x := by simp [read,value]

def tiles : Tiles where
  palette := (all A).map number
  next := fun d n => collect ((if d then P.step else P.walk) (read n))
  first := fun b => collect (P.load (some b))
  blank := collect (P.load none)
  west := collect P.west
  east := (all A).map number
  south := collect P.endRow

structure Fits (w : List Bool) (N : Nat) (u : Nat → Nat → A) : Prop where
  across : ∀ i j, i+1 < N → j < N → P.walk (u i j) (u (i+1) j)
  down : ∀ i j, i < N → j+1 < N → P.step (u i j) (u i (j+1))
  top : ∀ i, i < N → P.load w[i]? (u i 0)
  left : ∀ j, j < N → P.west (u 0 j)
  bottom : ∀ i, i < N → P.endRow (u i (N-1))

def write {u} (h : P.Fits w N u) : Tiling P.tiles w N where
  paint := fun i j => number (u i j)
  valid := fun i j _ _ => List.mem_map_of_mem (mem _)
  horizontal := by
    intro i j p q
    simp only [tiles,Bool.false_eq_true,↓reduceIte,decode,in_table]
    exact h.across i j p q
  vertical := by
    intro i j p q
    simp only [tiles,↓reduceIte,decode,in_table]
    exact h.down i j p q
  initial := fun i p b e => (in_table _ _).mpr (e ▸ h.top i p)
  rest := fun i p e => (in_table _ _).mpr ((List.getElem?_eq_none e) ▸ h.top i p)
  left := fun j q => (in_table _ _).mpr (h.left j q)
  right := fun _ _ _ _ => List.mem_map_of_mem (mem _)
  bottom := by
    intro i j p q
    rw [show j=N-1 by omega]
    exact (in_table _ _).mpr (h.bottom i p)

theorem fits (b : Tiling P.tiles w N) : P.Fits w N (fun i j => read (b.paint i j)) := by
  have e (i j) (p : i<N) (q : j<N) : number (read (A:=A) (b.paint i j))=b.paint i j := by
    obtain ⟨x,_,k⟩ := List.mem_map.mp (b.valid i j p q)
    rw [← k,decode]
  constructor
  · intro i j p q
    exact (in_table _ _).mp (by rw [e _ _ p q]; exact b.horizontal _ _ p q)
  · intro i j p q
    exact (in_table _ _).mp (by rw [e _ _ p q]; exact b.vertical _ _ p q)
  · intro i p
    apply (in_table _ _).mp
    rw [e i 0 p (by omega)]
    cases k : w[i]? with
    | some u => exact b.initial i p u k
    | none => exact b.rest i p (List.getElem?_eq_none_iff.mp k)
  · intro j q
    exact (in_table _ _).mp (by rw [e 0 j (by omega) q]; exact b.left j q)
  · intro i p
    exact (in_table _ _).mp (by
      rw [e _ _ p (by omega)]
      exact b.bottom i (N-1) p (by omega))

theorem equivalent : Nonempty (Tiling P.tiles w N) ↔ ∃ u, P.Fits w N u :=
  ⟨fun ⟨b⟩ => ⟨_,P.fits b⟩,fun ⟨_,h⟩ => ⟨P.write h⟩⟩

end Palette
end
end ModalDL.Stack
