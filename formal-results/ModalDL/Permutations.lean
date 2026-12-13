import ModalDL.Occurrences

/-! Reconstruct a cluster on a constant domain by transporting local
structure along all class-preserving permutations of an equivalence role.
The identity permutation gives the actual denotations. -/
namespace ModalDL.Direct
open DL
variable {s : Sig} {d : DataMap}
namespace Permutations
variable (l : Model s d) (g : eqv l)

def localAt (v : Counterpart.World (access l g)) : Local s d where
  Obj := l.loc.Obj
  inhabited := l.loc.inhabited
  name := l.loc.name
  atom i x := l.loc.atom i (v.move x)
  edges a x y := l.loc.edges a.castSucc (v.move x) (v.move y)
  row x := l.loc.row (v.move x)
  bottom _ := l.loc.bottom _

def frame : Frame s d where
  World := Counterpart.World (access l g)
  loc := localAt l g
  ID := l.loc.Obj
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl
  point := Counterpart.actual _

def span : Span (frame l g) l where
  put := fun w => w.move
  inj := fun w => w.injects
  all := fun y => ⟨Counterpart.actual _,y,rfl⟩
  actual := fun _ => rfl
  atoms := fun _ _ _ => Iff.rfl
  rows := fun _ _ => rfl
  rel := by intro r _ w x y; cases r <;> rfl
  inside := fun _ _ w _ y _ => w.onto y
  forth := by
    intro w x v y e
    change (x : l.loc.Obj) = y at e
    subst y
    exact (access l g).trans ((access l g).symm (w.within x)) (v.within x)
  back := by
    intro w x y h
    obtain ⟨u,hu⟩ := Counterpart.realize (f:=access l g)
      ((access l g).trans (w.within x) h)
    exact ⟨u,x,rfl,hu⟩

theorem backward {t : Input s} (ok : Fragment t) (p : Ordinary (reduce t) d) :
    Holds t d := by
  obtain ⟨l,h,u,v⟩ := p
  have g : eqv l := fun r hr => h.roles r (List.mem_append_left _ hr)
  let e := span l g
  have onto : ∀ y, ∃ x, e.put (frame l g).point x = y := fun y => ⟨y,rfl⟩
  exact ⟨frame l g,⟨((e.laws t ok).mp h).2,e.backward onto _ _ ok.here u⟩,
    (frame l g).point,e.backward onto _ _ ok.there v⟩

end Permutations

theorem direct {t : Input s} (ok : Fragment t) (d) :
    Holds t d ↔ Ordinary (reduce t) d :=
  ⟨Union.forward ok,Permutations.backward ok⟩

theorem term_size (c : Expr s) : (translate c).units ≤ 4*c.units := by
  induction c with
  | label i => exact nomatch i
  | modal k c ih =>
    cases k <;> simp only [translate,Term.only,Term.units] <;> omega
  | _ => simp only [translate,Term.units] <;> omega

theorem direct_size (t : Input s) : (reduce t).size ≤ 12+4*t.size := by
  have rs := total_dom (fun r => (oldLaw r).units) RoleLaw.units (xs:=t.roles) (k:=1)
    (fun r _ => by cases r <;> simp [RoleLaw.units,oldLaw])
  have ds := total_dom (fun r => (data r).units) DataLaw.units (xs:=t.datas) (k:=1)
    (fun r _ => by cases r <;> simp [DataLaw.units,data])
  have h := total_dom _ _ (xs:=t.here) (k:=4) (fun c _ => term_size c)
  have g := total_dom _ _ (xs:=t.there) (k:=4) (fun c _ => term_size c)
  have p := total_dom (fun p : Expr s × Expr s => weight (translate p.1,translate p.2))
    weight (xs:=t.sub) (k:=4) (fun p _ => by
      have := term_size p.1
      have := term_size p.2
      simp only [weight]; omega)
  have eqvSize : total RoleLaw.units (equivalence s) = 9 := rfl
  rw [size_as_sum,size_as_sum]
  simp only [reduce,Task.structureSize,total_append,total_nil,eqvSize,total_map,Sig.size,more]
  omega

end ModalDL.Direct
