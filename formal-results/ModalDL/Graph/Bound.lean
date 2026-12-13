import ModalDL.Graph.Compression

namespace ModalDL.Graph
open DL Balance
variable {C E X : Type} {v : X → Star C E} {one : C → Prop} {r : Reverse E}
  {m : Nat}

def rows (c e : Nat) := c*(c*e)
def records (c e m : Nat) := Ledger.lengthBound (rows c e) (capacity c m)
def bits (c e m : Nat) := Ledger.bitBound (rows c e) (capacity c m)

theorem bounds_poly {p q k} (a : Polynomial p) (b : Polynomial q) (u : Polynomial k) :
    Polynomial (fun n => records (p n) (q n) (k n)) ∧
    Polynomial (fun n => bits (p n) (q n) (k n)) :=
  ⟨Ledger.length_poly (a.mul (a.mul b)) (capacity_poly a u),
    Ledger.bit_poly (a.mul (a.mul b)) (capacity_poly a u)⟩

structure Summary (v : X → Star C E) (s : Sheet (Star C E)) : Prop where
  source : ∀ z ∈ s, ∃ x, z.1=v x
  covers : ∀ x, ∃ z ∈ s, z.1.src=(v x).src

theorem Conditions.compress (h : Conditions v one m r) {cs : List C} {es : List E}
    (u : ∀ x, (v x).src ∈ cs) (z : ∀ x i, (v x).link i ∈ es) :
    ∃ s, Checked s one m r ∧ Summary v s ∧
      s.length ≤ records cs.length es.length m ∧ Sheet.short s (bits cs.length es.length m) := by
  let b := reserve v cs m
  have p := protect h u
  obtain ⟨tail,l,a,k,e⟩ := Ledger.compress p.nodup (h.correct cs es)
  let t : Sheet X := Sheet.base b ++ tail
  have y := reserve_size v cs m
  have d := requests_bound v r cs es
  have y' : b.length ≤ capacity cs.length m := y
  have d' : (requests v r cs es).length ≤ rows cs.length es.length := d
  have ln : t.length ≤ records cs.length es.length m := by
    have g := support_poly.mono d'
    change t.length ≤ Ledger.lengthBound _ _
    change t.length ≤ Ledger.lengthBound _ _ at l
    unfold Ledger.lengthBound at l ⊢
    omega
  have sz : Ledger.bitBound (requests v r cs es).length b.length ≤ bits cs.length es.length m := by
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (by have := support_poly.mono d'; omega) d'
  refine ⟨Sheet.convert t v,p.checked h u z k e,⟨?_,?_⟩,by simpa [Sheet.convert] using ln,?_⟩
  · rintro ⟨s,q⟩ b
    obtain ⟨x,_,rfl⟩ := representation b
    exact ⟨x,rfl⟩
  · intro x
    obtain ⟨q,f,g⟩ := p.keeps x
    refine ⟨(v q,.few 1),?_,g⟩
    exact List.mem_map.mpr ⟨(q,.few 1),List.mem_append_left _
      (List.mem_map.mpr ⟨q,f,rfl⟩),rfl⟩
  · rintro ⟨s,q⟩ b
    obtain ⟨x,hx,rfl⟩ := representation b
    exact ⟨(a _ hx).1,fun i hi => Nat.lt_of_lt_of_le ((a _ hx).2 i hi)
      (Nat.pow_le_pow_right (by decide) sz)⟩

end ModalDL.Graph
