import ModalDL.Translation

/-! An S5 cluster in which each identity has a coordinate in every
world. Presence is a separate, local predicate. A finite family of
witness worlds suffices when their modal types, including the rigid
names, can be matched bijectively. Multiplicities need not be finite. -/
namespace ModalDL.Outer
open Family Address
variable {n m : Nat} {p : Problem.{1} n m} {W : Type} {s : W → p.State}

def Total (c : Cluster p) :=
  ∀ w x v, ∃ y, c.loc w x = c.loc v y

structure Alignment {n m : Nat} {p : Problem.{1} n m} {W : Type}
    (s : W → p.State) (w v : W) where
  put : p.Obj (s w) → p.Obj (s v)
  keep : ∀ x, Match (p:=p) s w v x (put x)
  inj : ∀ x y, put x = put y → x = y
  onto : ∀ y, ∃ x, put x = y

abbrev Link {n m : Nat} {p : Problem.{1} n m} {W : Type} (s : W → p.State) :=
  Alignment (p:=p) s

namespace Alignment
variable {u v w : W}
def refl (p : Problem.{1} n m) (s : W → p.State) (w) : Link (p:=p) s w w :=
  ⟨id,fun _ => ⟨fun _ => Iff.rfl,rfl⟩,fun _ _ => id,fun _ => ⟨_,rfl⟩⟩

def trans (e : Link (p:=p) s u v) (f : Link (p:=p) s v w) : Link (p:=p) s u w :=
  ⟨fun x => f.put (e.put x),fun x => ⟨fun a => ((e.keep x).1 a).trans ((f.keep _).1 a),
    (e.keep x).2.trans (f.keep _).2⟩,fun x y h => e.inj x y (f.inj _ _ h),by
    intro z
    obtain ⟨y,rfl⟩ := f.onto z
    obtain ⟨x,rfl⟩ := e.onto y
    exact ⟨x,rfl⟩⟩

noncomputable def inverse (e : Link (p:=p) s u v) : Link (p:=p) s v u where
  put y := (e.onto y).choose
  keep y := by
    have h := e.keep (e.onto y).choose
    rw [(e.onto y).choose_spec] at h
    exact ⟨fun i => (h.1 i).symm,h.2.symm⟩
  inj x y h := (e.onto x).choose_spec.symm.trans ((congrArg e.put h).trans (e.onto y).choose_spec)
  onto x := ⟨e.put x,e.inj _ _ (e.onto _).choose_spec⟩

def classes (p : Problem.{1} n m) (s : W → p.State) (w : W) : Counterpart.Frame where
  Obj := p.Obj (s w)
  rel := Match (p:=p) s w w
  refl _ := ⟨fun _ => Iff.rfl,rfl⟩
  symm h := ⟨fun i => (h.1 i).symm,h.2.symm⟩
  trans h g := ⟨fun i => (h.1 i).trans (g.1 i),h.2.trans g.2⟩

theorem send (e : Link (p:=p) s v w) {x y} (h : Match (p:=p) s v w x y) :
    ∃ f : Link (p:=p) s v w, f.put x = y := by
  have rel : (classes p s w).rel (e.put x) y :=
    ⟨fun a => ((e.keep x).1 a).symm.trans (h.1 a),(e.keep x).2.symm.trans h.2⟩
  obtain ⟨t,ht⟩ := Counterpart.realize rel
  exact ⟨e.trans ⟨t.move,t.within,t.injects,t.onto⟩,ht⟩

end Alignment

/-- The alignment to the actual world names every object. Varying the
alignment realizes every witness while keeping the same objects in play. -/
theorem realize (good : Complete (p:=p) s)
    (links : ∀ u v, Nonempty (Link (p:=p) s u v)) : ∃ c : Cluster p, Total c := by
  obtain ⟨u,hu⟩ := good.point
  obtain ⟨v,hv⟩ := good.goal
  obtain ⟨k⟩ := links v u
  refine ⟨{
    World := (w : W) × Link (p:=p) s w u
    state := fun a => s a.fst
    ID := p.Obj (s u)
    loc := fun a => a.snd.put
    injects := fun a => a.snd.inj
    rigid := fun a b i => ((a.snd.keep _).1 i).mp rfl |>.trans (((b.snd.keep _).1 i).mp rfl).symm
    point := ⟨u,Alignment.refl p s u⟩
    witness := ⟨v,k⟩
    here := hu
    there := hv
    diamond := ?_
  },fun _ _ b => ?_⟩
  · intro a x i
    constructor
    · intro on
      obtain ⟨w,y,h,g⟩ := good.move a.fst x i on
      obtain ⟨e⟩ := links w u
      obtain ⟨f,hf⟩ := e.send (x:=y) (y:=a.snd.put x)
        ⟨fun j => (h.1 j).symm.trans ((a.snd.keep x).1 j),h.2.symm.trans (a.snd.keep x).2⟩
      exact ⟨⟨w,f⟩,y,hf.symm,g⟩
    · rintro ⟨b,y,h,g⟩
      have eq := (a.snd.keep x).2.trans ((congrArg (p.bits (s u)) h).trans (b.snd.keep y).2.symm)
      rw [eq]
      exact good.refl _ _ i g
  · rename_i a x
    obtain ⟨y,hy⟩ := b.snd.onto (a.snd.put x)
    exact ⟨y,hy.symm⟩

/-- Select witness worlds from a given cluster, so the selected states
inherit the identity maps of the original model. -/
def indexed (c : Cluster p) : Problem.{0} n m where
  State := c.World
  Obj w := p.Obj (c.state w)
  inhabited w := p.inhabited (c.state w)
  name w := p.name (c.state w)
  bits w := p.bits (c.state w)
  body w := p.body (c.state w)
  actual w := p.actual (c.state w)
  goal w := p.goal (c.state w)

def indexCluster (c : Cluster p) : Cluster (indexed c) :=
  ⟨c.World,id,c.ID,c.loc,c.injects,c.rigid,c.diamond,c.point,c.here,c.witness,c.there⟩

theorem select (c : Cluster p) :
    ∃ f : Code n m → c.World, Complete (p:=p) (fun w => c.state (f w)) := by
  obtain ⟨q⟩ := Samples.exists_iff.mpr (indexCluster c).supports
  have h := (Family.ofSamples q).pull read (fun w => ⟨write w,read_write w⟩)
  exact ⟨fun w => q.state (read w),h.agree,h.refl,h.move,h.point,h.goal⟩

end ModalDL.Outer
