import ModalDL.Fill

/-! Equisatisfiability with a single ordinary theory. The function
'reduce' contains neither oracle calls nor choices of interpretations. -/
namespace ModalDL.Target
open DL Address
variable {s : Sig} {m : Nat} {d : DataMap} {t : Flat s m}

namespace Bundle
variable (b : Bundle t d)

theorem uniform : Uniform b.model := by
  rintro a ⟨c,x⟩ ⟨v,y⟩ hx hy
  have eqx := ((b.slice c).name_iff b.layout (.inl a) x).mp hx
  have eqy := ((b.slice v).name_iff b.layout (.inl a) y).mp hy
  subst x y
  exact ((b.slice c).agree (b.slice v) b.layout _ _).mpr (b.good.agree c v a)

theorem reach : Reaches t b.model := by
  constructor
  · rintro ⟨c,x⟩ i bit
    rw [b.labels] at bit
    obtain ⟨v,y,e,g⟩ := b.good.move c x i bit
    exact ⟨⟨v,y⟩,e,((b.slice v).formula b.layout _ (cover_body t i) y).mpr g⟩
  · rintro i ⟨c,x⟩ ⟨v,y⟩ g
    exact ((b.slice c).agree (b.slice v) b.layout x y).mpr g

theorem packed : Packed t b.model := by
  refine ⟨b.layout,b.data,b.keys,?_,?_,b.uniform,b.reach,?_,?_⟩
  · intro r hr w
    obtain ⟨c,rfl⟩ := b.covers w
    exact ((b.slice c).role b.layout r).mpr ((b.state c).property.roles r hr)
  · rintro ⟨c,x⟩
    exact ((b.slice c).point b.layout x).mpr
      ⟨fun p hp => (b.state c).property.sub p hp x,b.good.refl c x⟩
  · obtain ⟨c,hc⟩ := b.good.point
    exact ⟨b.center c,((b.slice c).present b.layout _ (fun _ => t.task.here_mem)).mpr hc⟩
  · obtain ⟨c,hc⟩ := b.good.goal
    exact ⟨b.center c,((b.slice c).present b.layout _ (fun _ => t.task.there_mem)).mpr hc⟩

end Bundle

theorem pack_correct (t : Flat s m) (d : DataMap) :
    (∃ diag, Supported (t.problem d) diag) ↔ Consistent d (pack t) := by
  constructor
  · rintro ⟨diag,z⟩
    obtain ⟨f⟩ := Samples.exists_iff.mpr z
    exact ⟨_,(pack_iff ..).mpr (Bundle.ofSamples f).packed⟩
  · rintro ⟨l,hl⟩
    exact ((pack_iff ..).mp hl).unpack

def reduce (t : Input s) := pack (compile t)

theorem reduce_correct (t : Input s) (d : DataMap) :
    Holds t d ↔ Consistent d (reduce t) := by
  rw [compile_correct,cluster_iff,pack_correct]
  rfl

end ModalDL.Target
