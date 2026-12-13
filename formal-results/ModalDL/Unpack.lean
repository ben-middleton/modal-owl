import ModalDL.Witness

/-! Turn a family of mutually supporting local interpretations into
a diagram. The family can have any size and need not contain all
addresses. -/
namespace ModalDL

namespace Family
variable {n m : Nat} {p : Problem n m} {W : Type} (s : W → p.State)

def Match (w v : W) (x : p.Obj (s w)) (y : p.Obj (s v)) :=
  (∀ a, x = p.name (s w) a ↔ y = p.name (s v) a) ∧ p.bits (s w) x = p.bits (s v) y

structure Complete : Prop where
  agree : ∀ w v a, Match s w v (p.name (s w) a) (p.name (s v) a)
  refl : ∀ w x i, p.body (s w) x i → p.bits (s w) x i = true
  move : ∀ w x i, p.bits (s w) x i = true → ∃ v y, Match s w v x y ∧ p.body (s v) y i
  point : ∃ w, p.actual (s w)
  goal : ∃ w, p.goal (s w)

theorem supports (z : Complete (p:=p) s) : ∃ d, Supported p d := by
  classical
  obtain ⟨w,hw⟩ := z.point
  let d : Diagram n m := {
    same := fun a b => decide (p.name (s w) a = p.name (s w) b)
    fixed := fun a => p.bits (s w) (p.name (s w) a)
    allowed := fun t => decide (∃ u x, Unnamed p (s u) x ∧ p.bits (s u) x = t)
  }
  have adm (v) : Admits p d (s v) := by
    refine ⟨fun a b => ?_,fun a => (z.agree v w a).2,z.refl v,?_⟩
    · simp only [d,decide_eq_true_iff]
      exact (z.agree v w a).1 b
    · intro x hx
      simp only [d,decide_eq_true_iff]
      exact ⟨v,x,hx,rfl⟩
  refine ⟨d,?_⟩
  intro q hq
  cases q with
  | point => exact ⟨_,adm w,hw⟩
  | goal =>
    obtain ⟨u,hu⟩ := z.goal
    exact ⟨_,adm u,hu⟩
  | named a i =>
    obtain ⟨v,y,hy,g⟩ := z.move w (p.name (s w) a) i hq
    rw [(hy.1 a).mp rfl] at g
    exact ⟨_,adm v,g⟩
  | other t i =>
    simp only [Need.active,d,Bool.and_eq_true,decide_eq_true_iff] at hq
    obtain ⟨⟨u,x,hx,rfl⟩,on⟩ := hq
    obtain ⟨v,y,hy,g⟩ := z.move u x i on
    exact ⟨_,adm v,y,fun a e => hx a ((hy.1 a).mpr e),hy.2.symm,g⟩

end Family

namespace Target.Packed
open DL Cut
variable {s : Sig} {m : Nat} {d : DataMap} {t : Flat s m} {l : Model s m d}
    (z : Packed t l)

noncomputable def state (w : Center l) : t.State d :=
  ⟨take z.layout w,{
    roles := fun r hr => ((slice z.layout z.data w).role z.layout r).mp (z.roles r hr w)
    datas := row_laws z.layout z.data w
    sub := fun p hp x => (((slice z.layout z.data w).point z.layout x).mp (z.sub _)).1 p hp
    keys := Cut.keys z.layout z.data z.keys w
  }⟩

theorem complete : Family.Complete (p:=t.problem d) z.state := by
  let h := z.layout
  let e := slice h z.data
  constructor
  · intro w v a
    exact ((e w).agree (e v) h ((take h w).loc.rigid a) ((take h v).loc.rigid a)).mp
      (z.uniform a _ _ (((e w).name_iff h _ _).mpr rfl) (((e v).name_iff h _ _).mpr rfl))
  · intro w x i
    exact (((e w).point h x).mp (z.sub _)).2 i
  · intro w x i b
    obtain ⟨y,r,hy⟩ := z.reach.step ((e w).put x) i (by rw [(e w).labels]; exact b)
    obtain ⟨v,hv⟩ := h.locate y
    obtain ⟨a,rfl⟩ := (e v).onto y hv
    exact ⟨v,a,((e w).agree (e v) h x a).mp (z.reach.move i _ _ r),
      ((e v).formula h _ (cover_body t i) a).mp hy⟩
  · obtain ⟨w,p⟩ := z.here
    exact ⟨w,((e w).present h _ (fun _ => t.task.here_mem)).mp p⟩
  · obtain ⟨v,p⟩ := z.there
    exact ⟨v,((e v).present h _ (fun _ => t.task.there_mem)).mp p⟩

include z in
theorem unpack : ∃ diagram, Supported (t.problem d) diagram :=
  Family.supports (p:=t.problem d) z.state z.complete

end Target.Packed
end ModalDL
