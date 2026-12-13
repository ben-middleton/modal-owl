import ModalDL.Grid.Chains

namespace ModalDL.Grid.Code
open DL Lower
variable {n : Nat}

def closes (m : M n) (x y z : Name n) :=
  ∀ p q r, m.edge x p q → m.edge y q r → m.edge z p r

def parallel (m : M n) (x y z : Name n) := closes m x y z ∧ closes m y x z

def obeys (m : M n) (rs : List (RoleLaw (sig n))) :=
  ∀ r ∈ rs, r.holds (fun e => e.eval m.edge)

theorem closes_iff (m : M n) (x y z) :
    (chain x y z).holds (fun e => e.eval m.edge) ↔ closes m x y z := by
  constructor
  · exact fun h p q r a b => h p r ⟨q,a,r,b,rfl⟩
  · rintro h p r ⟨q,a,u,b,k⟩
    change u = r at k
    exact k ▸ h p q u a b

structure Hierarchy (m : M n) : Prop where
  baseCase : ∀ d, parallel m (base n none) (base n (some d)) (mixed 0 d)
  powerCase : ∀ i : Fin n, closes m (power i.castSucc) (power i.castSucc) (power i.succ)
  moveCase : ∀ i : Fin n, ∀ d, parallel m (power i.castSucc)
    (mixed i.castSucc d) (mixed i.succ d)

theorem conforms (m : M n) : obeys m (hierarchy n) ↔ Hierarchy m := by
  simp only [obeys,hierarchy,List.forall_mem_append,List.forall_mem_flatMap,DL.fin_mem,
    true_implies,first,level,both]
  simp [closes_iff]
  constructor
  · rintro ⟨⟨u,v⟩,p⟩
    exact ⟨fun | false => u | true => v,fun i => (p i).1.1,fun i =>
      fun | false => (p i).1.2 | true => (p i).2⟩
  · intro h
    exact ⟨⟨h.baseCase false,h.baseCase true⟩,fun i =>
      ⟨⟨h.powerCase i,h.moveCase i false⟩,h.moveCase i true⟩⟩

namespace Hierarchy
variable {m : M n} (h : Hierarchy m)
include h

theorem powers (i : Fin (n+1)) {x y} (e : Line (site m).track (2^i.val) x y) :
    m.edge (power i) x y := by
  induction i using Fin.induction generalizing x y with
  | zero =>
    obtain ⟨z,b,k⟩ := (show Line _ 1 x y from e)
    change z=y at k
    exact k ▸ b
  | succ i ih =>
    rw [Fin.val_succ,Nat.pow_succ,Nat.mul_two,line_add] at e
    obtain ⟨z,p,q⟩ := e
    exact h.powerCase i x z y (ih p) (ih q)

theorem shifts (i : Fin (n+1)) (d) {x y}
    (e : Across (site m).track ((site m).move d) (2^i.val) x y) :
    m.edge (mixed i d) x y := by
  induction i using Fin.induction generalizing x y with
  | zero =>
    change Across _ _ 1 x y at e
    obtain ⟨i,j,u,v,k,b,l,t⟩ := e
    rcases (show i=0 ∨ i=1 by omega) with r|r
    · subst i
      change x=u at b
      subst u
      rw [show j=1 by omega] at t
      exact (h.baseCase d).2 x v y l (h.powers 0 t)
    · subst i
      rw [show j=0 by omega] at t
      change v=y at t
      subst v
      exact (h.baseCase d).1 x u y (h.powers 0 b) l
  | succ i ih =>
    rw [Fin.val_succ,Nat.pow_succ,Nat.mul_two,across_add] at e
    rcases e with ⟨z,p,q⟩|⟨z,p,q⟩
    · exact (h.moveCase i d).1 x z y (h.powers i.castSucc p) (ih q)
    · exact (h.moveCase i d).2 x z y (ih p) (h.powers i.castSucc q)

end Hierarchy
end ModalDL.Grid.Code
