import ModalDL.Outer.Steps

/-! Packing and unpacking with one shared carrier. The address bits name
templates. A template may supply many worlds via different alignments. -/
namespace ModalDL.Outer
open DL Target Address
variable {n m : Nat} {p : Problem.{1} n m}
variable {s : Sig} {t : Flat s m} {d : DataMap}

namespace Total
variable {c : Cluster p} (h : Total c)

noncomputable def send (h : Total c) (u v) (x : p.Obj (c.state u)) : p.Obj (c.state v) :=
  (h u x v).choose

theorem sent (u v x) : c.loc u x = c.loc v (h.send u v x) := (h u x v).choose_spec

theorem same {u v x y} (g : c.loc u x = c.loc v y) (a) :
    x = p.name (c.state u) a ↔ y = p.name (c.state v) a := by
  constructor
  · rintro rfl; exact c.injects v _ _ (g.symm.trans (c.rigid ..))
  · rintro rfl; exact c.injects u _ _ (g.trans (c.rigid ..))

theorem inject (u v x y) (e : h.send u v x = h.send u v y) : x = y :=
  c.injects u _ _ ((h.sent u v x).trans ((congrArg (c.loc v) e).trans (h.sent u v y).symm))

theorem onto (u v y) : ∃ x, h.send u v x = y :=
  ⟨h.send v u y,c.injects v _ _ ((h.sent ..).symm.trans (h.sent v u y).symm)⟩

end Total

section Build
variable {c : Cluster (t.problem d)} (h : Total c) (f : Code s.names m → c.World)
    (ok : Family.Complete (p:=t.problem d) (fun i => c.state (f i)))

noncomputable def build (h : Total c) (f : Code s.names m → c.World)
    (ok : Family.Complete (p:=t.problem d) (fun i => c.state (f i))) : Bundle t d where
  state i := c.state (f i)
  good := ok
  chosen i := h.send c.point (f i) (Classical.choice ((t.problem d).inhabited _))
  next i a := h.send (f a) (f (full i a))
  next_chosen _ _ := c.injects _ _ _ ((h.sent ..).symm.trans ((h.sent ..).symm.trans (h.sent ..)))

theorem balanced : Balanced (build h f ok).model := by
  let b := build h f ok
  constructor
  · rintro i _ ⟨a,x⟩ ⟨v,y⟩ ⟨ha,rfl⟩ ⟨hv,eq⟩
    have code : full i a = full i v := congrArg Sigma.fst eq
    have av : a = v := by
      funext j
      by_cases g : j = i
      · subst j; exact ha.trans hv.symm
      · simpa only [full,if_neg g] using congrFun code j
    subst v
    have eq' := h.inject (f a) (f (full i a)) x y (eq_of_heq (Sigma.mk.inj eq).2)
    subst y
    rfl
  · rintro i ⟨a,x⟩ off
    rw [b.code] at off
    exact ⟨⟨full i a,b.next i a x⟩,⟨off,rfl⟩,
      by rw [b.code]; simp [full]⟩
  · rintro i ⟨a,x⟩ on
    rw [b.code] at on
    change a i = true at on
    generalize e : erase i a = v
    have eq : full i v = a := e ▸ full_erase i a on
    obtain ⟨y,hy⟩ := h.onto (f v) (f (full i v)) (eq.symm ▸ x)
    have off := ((erase_iff ..).mp e).1
    refine ⟨⟨v,y⟩,⟨off,?_⟩,by rw [b.code]; exact off⟩
    change (⟨a,x⟩ : b.Obj) = ⟨full i v,h.send _ (f (full i v)) y⟩
    rw [hy]
    subst a
    rfl
  · rintro i ⟨a,x⟩ _ ⟨_,rfl⟩
    apply ((b.slice a).agree (b.slice (full i a)) b.layout x (b.next i a x)).mpr
    have e := h.sent (f a) (f (full i a)) x
    exact ⟨Total.same e,c.same_bits _ _ _ _ e⟩
end Build

def pack (t : Flat s m) := Target.pack t ++ balance s m

theorem pack_correct (t : Flat s m) (d : DataMap) :
    (∃ c : Cluster (t.problem d), Total c) ↔ Consistent d (pack t) := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨f,ok⟩ := select c
    exact ⟨_,(sat_append ..).mpr ⟨(pack_iff ..).mpr (build h f ok).packed,
      (balance_iff ..).mpr (balanced h f ok)⟩⟩
  · rintro ⟨l,hl⟩
    obtain ⟨a,g⟩ := (sat_append ..).mp hl
    have z := (pack_iff ..).mp a
    exact realize z.complete (((balance_iff ..).mp g).links z)

def holds (t : Input s) (d : DataMap) :=
  ∃ f : Frame s d, f.Shared ∧ Valid t f ∧ ∃ w, Required (view f w) t.there

def reduce (t : Input s) := pack (compile t)

theorem reduce_correct (t : Input s) (d : DataMap) :
    holds t d ↔ Consistent d (reduce t) := by
  rw [reduce,←pack_correct]
  constructor
  · rintro ⟨f,m,h⟩
    obtain ⟨c,hc⟩ := expand_at t f h
    exact ⟨c,hc m⟩
  · rintro ⟨c,h⟩
    exact ⟨recover (compile t) d c,h,restore_at t c⟩

end ModalDL.Outer
