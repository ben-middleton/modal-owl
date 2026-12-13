import ModalDL.Certificate.Select

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance Classical
noncomputable section
variable {s : Sig} {m : Nat} {d : DataMap}
variable (l : Model s m d) (t : Theory s m) (b : Bank (Node s m))

def point (x y : l.Obj) : Item :=
  ⟨paint l t b y, label l x y,decide (x ∈ picked l t y)⟩

def draw (x : l.Obj) : Local :=
  ⟨paint l t b x,(picked l t x).map (point l t b x)⟩

theorem length (x) : (draw l t b x).list.length=(picked l t x).length :=
  List.length_map _

def pos (x) (i : (draw l t b x).Pos) : Fin (picked l t x).length := Fin.cast (length ..) i
def aim (x) (i : (draw l t b x).Pos) := (picked l t x).get (pos l t b x i)

theorem item_eq (x i) : (draw l t b x).get i=point l t b x (aim l t b x i) := by
  simp [Star.get,draw,aim,pos]

theorem joint (x i) :
    (draw l t b x).shared i ↔ x ∈ picked l t (aim l t b x i) := by
  rw [Star.shared,item_eq,point]
  exact decide_eq_true_iff

def network : Wiring (draw l t b) revEdge where
  aim := aim l t b
  colour := by intro x i; rw [Star.dest,item_eq]; rfl
  separate := fun x i j e => Fin.ext (congrArg (Fin.val (n:=(picked l t x).length)) (get_inj (distinct_picked l t x)
    (i:=pos l t b x i) (j:=pos l t b x j) e))
  different := fun x i => ((picked_iff l t x _).mp ((picked l t x).get_mem (pos ..))).2
  paired := by
    intro x i k
    obtain ⟨j,h⟩ := List.mem_iff_get.mp ((joint ..).mp k)
    let v := Fin.cast (length l t b (aim l t b x i)).symm j
    have e : aim l t b (aim l t b x i) v=x := h
    exact ⟨v,e,by rw [Star.link,Star.link,item_eq,item_eq,e]; rfl⟩
  no_return := by
    intro x i y j e k
    apply (joint ..).mpr
    subst y
    exact List.mem_iff_get.mpr ⟨pos l t b _ j,k⟩

theorem edge_mem (x i) : (draw l t b x).link i ∈ pairs s m := by
  rw [Star.link,item_eq]
  exact label_mem ..

variable {t} {c : C s m} {r : Target.Op s m}

theorem hit_count (g : converse (rel l)) (x : l.Obj) (i : c ∈ terms t) (v) :
    takeCount (row (draw l t b x)) (query r c v) =
    takeCount (x::picked l t x) (fun y => l.rel r x y ∧ (l.atC c y ↔ v=true)) := by
  let p (y : l.Obj) := l.rel r x y ∧ (l.atC c y ↔ v=true)
  let q := query r c v
  have same (y) : p y ↔ q (point l t b x y) := by
    simp only [p,q,query,point,paint_iff _ _ _ i,label_iff,rel_norm g]
  have k := image_count (picked l t x) (fun y _ => same y)
  have e : q ⟨paint l t b x,loopAt (paint l t b x),true⟩ ↔ p x := by
    simp only [p,q,query,paint_iff _ _ _ i,loop_iff,rel_norm g]
  change takeCount (⟨paint l t b x,loopAt (paint l t b x),true⟩ :: (picked l t x).map (point l t b x)) q=takeCount (x::picked l t x) p
  by_cases a : p x
  · simpa [takeCount,Balance.choose,e.mpr a,a] using k
  · simpa [takeCount,Balance.choose,mt e.mp a,a] using k

end
end ModalDL.Certificate
