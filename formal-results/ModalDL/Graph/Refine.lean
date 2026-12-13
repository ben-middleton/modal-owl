import ModalDL.Graph.Colour

namespace ModalDL.Graph
open DL Balance
variable {U C E X : Type} {r : Reverse E} {v : X → Star U E}

def Star.map (f : C → U) (s : Star C E) : Star U E :=
  ⟨f s.src,s.list.map (fun h => ⟨f h.dest,h.edge,h.joint⟩)⟩

namespace Wiring
variable (w : Wiring v r) (c : X → C)

def marked (x : X) : Star C E :=
  ⟨c x,(List.finRange (v x).list.length).map fun i =>
    ⟨c (w.aim x i),(v x).link i,((v x).get i).joint⟩⟩

@[simp] theorem length (x) : (w.marked c x).list.length=(v x).list.length := by
  simp [marked]

def lift (x) (i : (v x).Pos) : (w.marked c x).Pos := Fin.cast (w.length c x).symm i
def old (x) (i : (w.marked c x).Pos) : (v x).Pos := Fin.cast (w.length c x) i
@[simp] theorem old_lift (x i) : w.old c x (w.lift c x i)=i := rfl
@[simp] theorem lift_old (x i) : w.lift c x (w.old c x i)=i := rfl

theorem get (x i) : (w.marked c x).get i =
    ⟨c (w.aim x (w.old c x i)),(v x).link (w.old c x i),((v x).get (w.old c x i)).joint⟩ := by
  simp [Star.get,marked,old]; exact ⟨rfl,rfl⟩

theorem dest (x i) : (w.marked c x).dest i = c (w.aim x (w.old c x i)) := by
  rw [Star.dest,w.get]
theorem link (x i) : (w.marked c x).link i = (v x).link (w.old c x i) := by
  rw [Star.link,w.get]
theorem shared (x i) : (w.marked c x).shared i ↔ (v x).shared (w.old c x i) := by
  rw [Star.shared,w.get]; rfl

theorem erase (f : C → U) (e : ∀ x, f (c x)=(v x).src) (x) :
    (w.marked c x).map f=v x := by
  have h : (List.finRange (v x).list.length).map (v x).get = (v x).list := by
    apply List.ext_getElem <;> simp [Star.get]
  simp only [Star.map,marked,List.map_map,Function.comp_def,e,w.colour]
  change Star.mk (v x).src ((List.finRange _).map (v x).get) = _
  rw [h]

def upgraded : Wiring (w.marked c) r where
  aim := fun x i => w.aim x (w.old c x i)
  colour := fun x i => (w.dest c x i).symm
  separate := fun x i j h => congrArg (w.lift c x) (w.separate _ _ _ h)
  different := fun _ _ => w.different _ _
  paired := by
    intro x i e
    obtain ⟨j,a,b⟩ := w.paired x _ ((w.shared c x i).mp e)
    exact ⟨w.lift c _ j,a,by rw [w.link,w.link,old_lift]; exact b⟩
  no_return := fun x i y j a b => (w.shared c x i).mpr (w.no_return _ _ _ _ a b)

def next (x) := (List.finRange (v x).list.length).map (w.aim x)
def near (x) := w.next x ++ (w.next x).flatMap w.next

@[simp] theorem mem_next (x) (i) : w.aim x i ∈ w.next x :=
  List.mem_map_of_mem (fin_mem i)

theorem near_limit {m} (h : ∀ x, (v x).list.length ≤ m) (x) :
    (w.near x).length ≤ m+m*m := by
  have k (y) : (w.next y).length ≤ m := by simpa [next] using h y
  rw [near,List.length_append]
  exact Nat.add_le_add (k x)
    (Nat.le_trans (flat_le _ _ m k) (Nat.mul_le_mul_right m (k x)))

theorem back {x i} (h : (v x).shared i) : x ∈ w.next (w.aim x i) := by
  obtain ⟨j,a,_⟩ := w.paired _ i h
  exact List.mem_map.mpr ⟨j,fin_mem _,a⟩

end Wiring
end ModalDL.Graph
