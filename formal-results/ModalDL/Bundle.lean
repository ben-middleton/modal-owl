import ModalDL.Unpack

/-! Every finite support table expands to a complete family on Boolean
addresses. Codes outside the image of 'write' may reuse any good row. -/
namespace ModalDL
namespace Family
variable {n m : Nat} {p : Problem n m} {W V : Type} {s : W → p.State}

theorem Complete.pull (z : Complete (p:=p) s) (f : V → W) (onto : ∀ w, ∃ v, f v = w) :
    Complete (p:=p) (fun v => s (f v)) := by
  refine ⟨fun w v => z.agree (f w) (f v),fun w => z.refl (f w),?_,?_,?_⟩
  · intro w x i on
    obtain ⟨u,y,hy,g⟩ := z.move (f w) x i on
    obtain ⟨v,rfl⟩ := onto u
    exact ⟨v,y,hy,g⟩
  · obtain ⟨w,hw⟩ := z.point
    obtain ⟨v,rfl⟩ := onto w
    exact ⟨v,hw⟩
  · obtain ⟨w,hw⟩ := z.goal
    obtain ⟨v,rfl⟩ := onto w
    exact ⟨v,hw⟩

theorem ofSamples {diag : Diagram n m} (z : Samples p diag) :
    Complete (p:=p) z.state := by
  have names (w v a) : Match (p:=p) z.state w v (p.name (z.state w) a) (p.name (z.state v) a) :=
    ⟨fun b => ((z.fits w).eq a b).trans ((z.fits v).eq a b).symm,
      ((z.fits w).stable a).trans ((z.fits v).stable a).symm⟩
  refine ⟨names,fun w => (z.fits w).refl,?_,⟨.point,z.realizes .point rfl⟩,⟨.goal,z.realizes .goal rfl⟩⟩
  intro w x i hi
  by_cases unnamed : Unnamed p (z.state w) x
  · let b := p.bits (z.state w) x
    have on : (Need.other b i).active diag = true :=
      by simp only [Need.active,b,Bool.and_eq_true,(z.fits w).cover x unnamed,hi,and_self]
    obtain ⟨y,hy,t,g⟩ := z.realizes (.other b i) on
    refine ⟨.other b i,y,⟨?_,t.symm⟩,g⟩
    exact fun a => iff_of_false (unnamed a) (hy a)
  · obtain ⟨a,rfl⟩ := Classical.byContradiction (fun no => unnamed
      (fun a h => no (show ∃ i, x = p.name (z.state w) i from ⟨a,h⟩)))
    rw [(z.fits w).stable] at hi
    exact ⟨.named a i,_,names w _ a,z.realizes (.named a i) hi⟩

end Family

namespace Target
open Address DL

structure Bundle (t : Flat s m) (d : DataMap) where
  state : Code s.names m → t.State d
  good : Family.Complete (p:=t.problem d) state
  chosen : ∀ c, (state c).val.loc.Obj
  -- In the shared-domain construction a digit step transports *every*
  -- identity. The occurrence-only construction just links the centres.
  next : ∀ i c, (state c).val.loc.Obj → (state (full i c)).val.loc.Obj
  next_chosen : ∀ i c, next i c (chosen c) = chosen (full i c)

namespace Bundle
variable {s : Sig} {m : Nat} {d : DataMap} {t : Flat s m} (b : Bundle t d)
abbrev Index (s : Sig) (m : Nat) := Code s.names m

noncomputable def ofSamples {diag} (z : Samples (t.problem d) diag) : Bundle t d :=
  ⟨fun c => z.state (read c), (Family.ofSamples z).pull read (fun w => ⟨write w,read_write w⟩),
    fun _ => Classical.choice (Local.inhabited _),fun _ _ _ => Classical.choice (Local.inhabited _),
    fun _ _ => rfl⟩

abbrev world (c : Index s m) := (b.state c).val
abbrev Obj := (c : Index s m) × (b.world c).loc.Obj

noncomputable def root (c : Index s m) : b.Obj := ⟨c,b.chosen c⟩
def person (c : Index s m) (a : Person s) : b.Obj := ⟨c,(b.world c).loc.name a⟩

def values (x : b.Obj) (a : Fin s.names) : Row s d :=
  (b.world x.fst).loc.row ((b.world x.fst).loc.rigid a)

def separated (x : b.Obj) (g : Guard s) :=
  ∀ v, b.values x g.left g.prop v → b.values x g.right g.prop v → False

noncomputable def unary : Atom s m → b.Obj → Prop
  | .old i, x => (b.world x.fst).loc.atom i x.snd
  | .centre, x => x = b.root x.fst
  | .digit i, x => x.fst i = true
  | .label i, x => (b.world x.fst).bits x.snd i = true
  | .flag g, x => b.separated x g

noncomputable def edge : Letter s m → b.Obj → b.Obj → Prop
  | .old r, x, y => ∃ z, y = ⟨x.fst,z⟩ ∧ (b.world x.fst).loc.edges r x.snd z
  | .zone, x, y => x.fst = y.fst
  | .home, x, y => y = b.root x.fst
  | .spoke a, x, y => x = b.root x.fst ∧ y = b.person x.fst a
  | .step i, x, y => x.fst i = false ∧ y = ⟨full i x.fst,b.next i x.fst x.snd⟩
  | .witness _, x, y => Similar (b.world x.fst) (b.world y.fst) x.snd y.snd

noncomputable def field : Field s → b.Obj → d.Val → Prop
  | .old p, x, v => (b.world x.fst).loc.row x.snd (some p) v
  | .stored a p, x, v => b.values x a (some p) v
  | .copy g a p, x, v => b.separated x g ∧ b.values x a (some p) v
  | .pool a u, x, v => pool (b.values x a) u v
  | .part g a u, x, v => b.separated x g ∧ pool (b.values x a) u v

noncomputable def model : Model s m d where
  Obj := b.Obj
  anchor := b.root (fun _ => false)
  unary := b.unary
  edge := b.edge
  field := b.field

@[simp] theorem code (x : b.Obj) : b.model.code x = x.fst := by
  funext i
  exact Bool.eq_iff_iff.mpr (code_true b.model x i)

@[simp] theorem labels (x : b.Obj) : b.model.bits x = (b.world x.fst).bits x.snd := by
  funext i
  exact Bool.eq_iff_iff.mpr (bit_true b.model x i)

theorem layout : Layout b.model := by
  refine ⟨fun x => ⟨b.root x.fst,rfl,rfl⟩,?_,?_,fun _ _ _ _ e f => Eq.trans e.2 (Eq.symm f.2),
    ?_,?_,fun _ _ _ _ e f => Eq.trans e.2 (Eq.symm f.2),fun _ _ _ e => e.1,
    fun a x hx => ⟨b.person x.fst a,hx,rfl⟩,?_⟩
  · intro x y z e f
    have eq : b.root x.fst = b.root y.fst := Eq.trans (Eq.symm e) f
    have u := congrArg Sigma.fst eq
    exact u
  · intro x hx hz
    simp only [b.code] at hz
    exact Eq.trans hx (congrArg b.root (funext hz))
  · intro i x hx bit
    rw [b.code] at bit
    refine ⟨b.root (erase i x.fst),?_,rfl,?_⟩
    · refine ⟨(erase_iff i x.fst _).mp rfl |>.1,?_⟩
      change x = ⟨full i (erase i x.fst),b.next i _ (b.chosen _)⟩
      rw [b.next_chosen]
      change x = b.root (full i (erase i x.fst))
      rw [full_erase i _ bit]
      exact hx
    · rw [b.code]
      exact (erase_iff i x.fst _).mp rfl |>.1
  · intro i j ne x y e
    obtain ⟨_,rfl⟩ := e
    rw [b.code,b.code]
    exact (if_neg ne : (if j = i then true else x.fst j) = _).symm
  · intro r hr x y e
    rw [b.code,b.code]
    cases r with
    | old r =>
      obtain ⟨z,rfl,_⟩ := e
      rfl
    | zone => exact e
    | home => exact (congrArg Sigma.fst e).symm
    | spoke a => exact (congrArg Sigma.fst e.2).symm
    | step | witness => simp [aligned] at hr

end Bundle
end Target
end ModalDL
