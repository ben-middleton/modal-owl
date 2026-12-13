import ModalDL.Graph.Refine

namespace ModalDL.Graph
open DL Balance
variable {C E X : Type} {v : X → Star C E} {one : C → Prop} {r : Reverse E} {m : Nat}

theorem range_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j l k h e
  have b := congrArg Fin.val e
  simp only [List.getElem_finRange] at b
  exact Nat.ne_of_lt h b

namespace Wiring
variable (w : Wiring v r)

def returned (k : Key C E) (x y : X) :=
  ∃ i, (v y).shared i ∧ (v y).key i=k ∧ w.aim y i=x

theorem mate {k x} (h : (v x).sends k) : ∃ y, w.returned (k.rev r) x y := by
  obtain ⟨i,g,rfl⟩ := h
  obtain ⟨j,a,b⟩ := w.paired x i g
  have e := w.colour (w.aim x i) j
  rw [a] at e
  refine ⟨_,j,w.no_return _ _ _ _ a rfl,?_,a⟩
  rw [Star.key,Key.rev,Star.key,w.colour,← e,b]

theorem returns_unique (l : ∀ x, (v x).Valid one m) {k x y z}
    (p : w.returned k x z) (q : w.returned k y z) : x=y := by
  obtain ⟨i,a,u,rfl⟩ := p
  obtain ⟨j,b,e,rfl⟩ := q
  rw [(l z).separate i j (congrArg Key.dest (u.trans e.symm)) (.inr ⟨a,b⟩)]

include w in
theorem transfer (l : ∀ x, (v x).Valid one m) (k n)
    (h : Count n (fun x => (v x).sends k)) : Count n (fun x => (v x).sends (k.rev r)) := by
  obtain ⟨f,u,e⟩ := h
  let b (i) := (w.mate (u i)).choose
  have p (i) : w.returned (k.rev r) (f i) (b i) := (w.mate (u i)).choose_spec
  refine ⟨b,?_,?_⟩
  · intro i
    obtain ⟨j,g,k,_⟩ := p i
    exact ⟨j,g,k⟩
  · exact fun i j k => e i j (w.returns_unique l (p i) (k.symm ▸ p j))

include w in
theorem balances (l : ∀ x, (v x).Valid one m) (k) :
    size (fun x => (v x).sends k)=size (fun x => (v x).sends (k.rev r)) := by
  apply Size.ext; intro n
  rw [size_spec,size_spec]
  refine ⟨w.transfer l k n,fun a => ?_⟩
  simpa only [Key.twice] using w.transfer l (k.rev r) n a

include w in
theorem supply (g : ∀ x y, one (v x).src → (v x).src=(v y).src → x=y) (x d)
    (h : one (v x).src) : Count ((v x).requests d).length
      (fun y => (v y).src=d ∧ ¬(v y).asks (v x).src) := by
  let l := (v x).requests d
  have no : l.Nodup := nodup_filter _ (range_nodup _)
  refine ⟨fun i => w.aim x (l.get i),?_,fun i j e => get_inj no (w.separate _ _ _ e)⟩
  intro i
  obtain ⟨a,e⟩ := ((v x).member d _).mp (l.get_mem i)
  refine ⟨(w.colour ..).trans e,?_⟩
  rintro ⟨j,b⟩
  have k := g x _ h (b.symm.trans (w.colour _ j).symm)
  exact a (w.no_return _ _ _ _ rfl k.symm)

include w in
theorem conditions (l : ∀ x, (v x).Valid one m)
    (g : ∀ x y, one (v x).src → (v x).src=(v y).src → x=y)
    (h : ∀ x, ¬one (v x).src → Count (quota m) (fun y => (v y).src=(v x).src)) :
    Conditions v one m r :=
  ⟨l,g,h,fun x i => ⟨_,w.colour x i⟩,w.supply g,w.balances l⟩

end Wiring
end ModalDL.Graph
