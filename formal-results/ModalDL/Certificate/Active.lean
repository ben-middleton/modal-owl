import ModalDL.Certificate.SoundSelection

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance
variable {s : Sig} {m : Nat}
abbrev Scene (t : Theory s m) (b : Bank (Node s m)) (d : DataMap) := (system t b d).Model

namespace Scene
variable {t : Theory s m} {b : Bank (Node s m)} {d : DataMap}
  (l : Scene t b d)

def u (x : l.X) := (l.v x).src
def dest (x) (i : (l.v x).Pos) := l.wire.aim x i

def sent (x y : l.X) (e : Edge) := ∃ i, l.dest x i=y ∧ (l.v x).link i=e

def active (x y : l.X) (e : Edge) :=
  (x=y ∧ e=loopAt (l.u x)) ∨ l.sent x y e ∨ l.sent y x (marked e)

def base : Rel l.X s m :=
  fun r x y => r=.universal ∨ ∃ e, l.active x y e ∧ has e r

theorem chosen (x y : l.X) (e) : l.sent x y e → l.active x y e :=
  fun h => .inr (.inl h)

theorem arc (x i) : l.active x (l.dest x i) ((l.v x).link i) :=
  l.chosen _ _ _ ⟨i,rfl,rfl⟩

theorem self (x) : l.active x x (loopAt (l.u x)) := .inl ⟨rfl,rfl⟩

theorem ok (x) : Allowed t b d (l.v x) := l.legal x

theorem good (x i) : Good t b (l.v x) ((l.v x).get i) :=
  (l.ok x).edges _ ((l.v x).list.get_mem i)

theorem colour (x i) : l.u (l.dest x i)=(l.v x).dest i := l.wire.colour x i

variable {l} {x y : l.X} {e f : Edge}

theorem turn (h : l.active x y e) : l.active y x (marked e) := by
  rcases h with ⟨rfl,rfl⟩|k|k
  · exact l.self _
  · exact .inr (.inr k)
  · exact .inr (.inl k)

theorem only_sent (h : l.sent x y e) (k : l.sent x y f) : e=f := by
  obtain ⟨i,p,rfl⟩ := h
  obtain ⟨j,q,rfl⟩ := k
  rw [l.wire.separate _ _ _ (p.trans q.symm)]

theorem reciprocal (h : l.sent x y e) (k : l.sent y x f) : marked e=f := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,v,e⟩ := k
  obtain ⟨r,a,c⟩ := l.wire.paired x i (l.wire.no_return _ _ _ _ rfl v)
  exact only_sent ⟨r,a,c⟩ ⟨j,v,e⟩

theorem different (h : l.sent x y e) : x≠y := by
  obtain ⟨i,rfl,_⟩ := h
  exact Ne.symm (l.wire.different x i)

theorem deterministic (h : l.active x y e) (k : l.active x y f) : e=f := by
  rcases h with ⟨u,rfl⟩|a|a <;> rcases k with ⟨v,rfl⟩|c|c
  · rfl
  · exact (different c u).elim
  · exact (different c u.symm).elim
  · exact (different a v).elim
  · exact only_sent a c
  · exact congrArg marked (reciprocal a c)
  · exact (different a v.symm).elim
  · exact reciprocal a c
  · exact congrArg marked (only_sent a c)

theorem permitted (h : l.active x y e) : Line t b (l.u x) e (l.u y) := by
  rcases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,a⟩
  · exact (l.ok _).line
  · rw [l.colour]
    exact (l.good x i).forward
  · have k : e=marked ((l.v y).link i) := congrArg marked a.symm
    rw [k,l.colour]
    exact (l.good y i).back

theorem reverse (h : l.active x y e) (a : Node s m) : has e a.inv ↔ has (marked e) a := by
  rcases h with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,rfl,k⟩
  · exact (l.ok _).inverse a
  · exact (l.good x i).inverse a
  · have g : e=marked ((l.v y).link i) := congrArg marked k.symm
    rw [g]
    simpa only [twice] using ((l.good y i).inverse a.inv).symm

theorem explicit (h : l.active x y e) (a) : l.base a x y ↔ has e a := by
  refine ⟨?_,fun k => .inr ⟨e,h,k⟩⟩
  rintro (rfl|⟨f,k,g⟩)
  · exact (permitted h).top
  · rw [deterministic h k]; exact g

variable (l)
theorem inv : converse l.base := by
  have k (a x y) (g : l.base a.inv x y) : l.base a y x := by
    rcases g with k|⟨e,h,p⟩
    · exact .inl ((twice a).symm.trans (congrArg Node.inv k))
    exact .inr ⟨_,turn h,(reverse h a).mp p⟩
  exact fun a x y => ⟨k _ _ _,fun g => k a.inv y x (by rw [twice]; exact g)⟩

theorem traced : Traced t b l.u l.base := by
  refine ⟨fun x => (l.ok x).finish,?_⟩
  intro x y
  by_cases h : ∃ e, l.active x y e
  · obtain ⟨e,h⟩ := h
    rw [show (fun a => l.base a x y)=fun a => has e a from funext fun a => propext (explicit h a)]
    exact (permitted h).carry
  rw [show (fun a => l.base a x y)=fun a => a=.universal from
    funext fun _ => propext ⟨fun u => u.elim id (fun ⟨e,k,_⟩ => (h ⟨e,k⟩).elim),Or.inl⟩]
  exact l.pair x y

end Scene
end ModalDL.Certificate
