import ModalDL.Graph.Classes

namespace ModalDL.Graph.Wiring
open DL Balance
variable {X U C E : Type} {v : X → Star U E} {r : Reverse E} {m : Nat}
  (w : Wiring v r)

theorem relabel (f : U → C) (x) :
    w.marked (fun y => f (v y).src) x=(v x).map f := by
  have h : (List.finRange (v x).list.length).map (v x).get = (v x).list := by
    apply List.ext_getElem <;> simp [Star.get]
  simp only [Star.map,marked,w.colour]
  conv => rhs; arg 2; arg 2; rw [← h]
  rw [List.map_map]; rfl

def map (f : U → C) : Wiring (fun x => (v x).map f) r :=
  (funext (w.relabel f) : w.marked (fun y => f (v y).src) = fun x => (v x).map f)
    ▸ w.upgraded (fun y => f (v y).src)

theorem near_joint {x i} (e : (v x).shared i) : x ∈ w.near (w.aim x i) :=
  List.mem_append_left _ (w.back e)

theorem near_pair {x i} (e : (v x).shared i) (j) :
    w.aim x j ∈ w.near (w.aim x i) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,w.back e,w.mem_next x j⟩)

theorem label (len : ∀ x, (v x).list.length ≤ m) :
    ∃ f : X → Class U m, (∀ x, (f x).raw=(v x).src) ∧
      Conditions (w.marked f) Class.one m r := by
  obtain ⟨c,h⟩ := Colour.exists_colour w.near (w.near_limit len)
  let f := Class.assign (fun a => (v a).src) c
  refine ⟨f,fun _ => rfl,(w.upgraded f).conditions ?_
    (fun x y => Class.singleton x y) (fun x => Class.plentiful x)⟩
  intro x
  refine ⟨by rw [w.length]; exact len x,?_,?_⟩
  · intro i u z
    rw [w.dest] at u z
    rcases u with k|k
    · exact w.different x _ (Class.singleton _ _ k z)
    exact h _ _ (w.different x _) (w.near_joint ((w.shared _ _ _).mp k))
      (List.mem_append_left _ (w.mem_next x _)) (congrArg Class.colour z)
  · intro i j z u
    rw [w.dest,w.dest] at z
    rw [w.dest] at u
    refine congrArg (w.lift f x) (w.separate _ (w.old f x i) (w.old f x j) ?_)
    rcases u with k|⟨a,b⟩
    · exact Class.singleton _ _ k z
    exact Classical.byContradiction (fun e => h _ _ e (w.near_pair ((w.shared _ _ _).mp a) _)
      (w.near_pair ((w.shared _ _ _).mp b) _) (congrArg Class.colour z))

end ModalDL.Graph.Wiring
