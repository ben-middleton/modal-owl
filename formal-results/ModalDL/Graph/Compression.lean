import ModalDL.Graph.Reserve

namespace ModalDL.Graph
open DL Balance
noncomputable section
variable {C E X : Type} {v : X → Star C E} {one : C → Prop} {r : Reverse E}
  {m : Nat} {b : List X}

def keys (cs : List C) (es : List E) :=
  cs.flatMap fun c => cs.flatMap fun d => es.map fun e => Key.mk c d e

def requests (v : X → Star C E) (r : Reverse E) (cs : List C) (es : List E) :
    List (Match X) :=
  (keys cs es).map fun k => (fun x => (v x).sends k,fun x => (v x).sends (k.rev r))

theorem requests_bound (v : X → Star C E) (r : Reverse E) (cs es) :
    (requests v r cs es).length ≤ cs.length*(cs.length*es.length) := by
  rw [requests,List.length_map]
  exact flat_le _ _ _ (fun c => flat_le _ _ _ (by simp))

theorem Conditions.correct (h : Conditions v one m r) (cs es) :
    Ledger.correct (requests v r cs es) := by
  intro q e
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
  exact h.balances k

theorem Conditions.included (h : Conditions v one m r) {cs : List C} {es : List E}
    (u : ∀ x, (v x).src ∈ cs) (z : ∀ x i, (v x).link i ∈ es) (x i) :
    let k := (v x).key i
    (fun x => (v x).sends k,fun x => (v x).sends (k.rev r)) ∈ requests v r cs es := by
  obtain ⟨y,p⟩ := h.occurs x i
  have q := u y
  rw [p] at q
  exact List.mem_map.mpr ⟨(v x).key i,List.mem_flatMap.mpr ⟨_,u x,List.mem_flatMap.mpr
    ⟨_,q,List.mem_map.mpr ⟨_,z x i,rfl⟩⟩⟩,rfl⟩

theorem representation {l : Sheet X} {s : Star C E} {a}
    (e : (s,a) ∈ Sheet.convert l v) : ∃ x, (x,a) ∈ l ∧ s=v x := by
  obtain ⟨⟨x,u⟩,h,k⟩ := List.mem_map.mp e
  have y : u=a := (Prod.mk.inj k).2
  exact ⟨x,y ▸ h,(Prod.mk.inj k).1.symm⟩

namespace Protected
variable (p : Protected v b m) (h : Conditions v one m r)
include p

theorem keeps (x) : ∃ y ∈ b, (v y).src=(v x).src :=
  (one_count _).mp (p.colour x 1 (by unfold quota; omega) ((one_count _).mpr ⟨x,rfl⟩))

include h

theorem only {l : Sheet X} (k : Sheet.preserves l b) {x}
    (a : one (v x).src) : Sheet.value (fun y => (v y).src=(v x).src) l=.few 1 := by
  have all (y) (e : (v y).src=(v x).src) := h.single x y a e.symm
  have subset (y) (e : (v y).src=(v x).src) : y ∈ b := by
    obtain ⟨z,g,u⟩ := p.keeps x
    rw [← all z u,all y e] at g
    exact g
  rw [Sheet.preserves_counts p.nodup k _ subset]
  exact (one_iff (x:=x) (p:=fun y => (v y).src=(v x).src) rfl).mpr all

theorem checked {cs : List C} {es : List E} {tail : Sheet X}
    (u : ∀ x, (v x).src ∈ cs) (z : ∀ x i, (v x).link i ∈ es)
    (k : Sheet.preserves (Sheet.base b ++ tail) b)
    (e : ∀ q ∈ requests v r cs es, Sheet.value q.1 (Sheet.base b ++ tail) =
        Sheet.value q.2 (Sheet.base b ++ tail)) :
    Checked (Sheet.convert (Sheet.base b ++ tail) v) one m r := by
  constructor <;> rintro ⟨s,a⟩ hs <;> obtain ⟨x,_,rfl⟩ := representation hs
  · exact h.valid x
  · intro l
    rw [Sheet.convert_eq]
    exact p.only h k l
  · intro l
    rw [Sheet.convert_eq]
    exact Sheet.baseline _ p.nodup (p.colour x _ (Nat.le_refl _) (h.many x l))
  · intro i
    rw [Sheet.convert_eq]
    obtain ⟨y,g⟩ := h.occurs x i
    obtain ⟨q,bq,eq⟩ := p.keeps y
    exact Sheet.baseline _ p.nodup ((one_count _).mpr ⟨q,bq,eq.trans g⟩)
  · intro i l
    dsimp only
    rw [Sheet.convert_eq]
    have small : ((v x).requests ((v x).dest i)).length ≤ m := by
      apply Nat.le_trans (List.length_filter_le ..)
      rw [List.length_finRange]
      exact (h.valid x).length
    exact Sheet.baseline _ p.nodup (p.spare x i _ small (h.supply x _ l))
  · intro i _
    dsimp only
    rw [Sheet.convert_eq,Sheet.convert_eq]
    exact e _ (h.included u z x i)

end Protected
end
end ModalDL.Graph
