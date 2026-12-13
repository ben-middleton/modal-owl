import ModalDL.PackSize

namespace ModalDL.Target
open DL Address
variable {s : Sig} {m n : Nat} {t : Flat s m}

namespace Limits
variable (z : Limits t n)
include z

theorem roleLaw (r : RoleLaw s) (hr : r ∈ t.task.roles) :
    (roleRule (m:=m) r).units ≤ 10+3*n := by
  have := total_member RoleLaw.units hr
  have top := z.size
  unfold Flat.size Task.size Task.structureSize at top
  cases r with
  | incl rs a =>
    cases a <;> simp only [RoleLaw.units,roleRule,Ax.units,C.units,List.length_map] at * <;> omega
  | apart => simp only [roleRule,Ax.units]; omega

theorem sub_cost : cost (subRules t) ≤ n*(5+6*n) + n*(8+3*n) := by
  rw [subRules,cost,total_append]
  apply Nat.add_le_add
  · apply map_bound z.sub
    intro p hp
    have := z.root p.1 (by
      simp only [Task.roots,List.mem_append]
      exact Or.inl (Or.inr (Or.inl (List.mem_map_of_mem hp))))
    have := z.root p.2 (by
      simp only [Task.roots,List.mem_append]
      exact Or.inl (Or.inr (Or.inr (List.mem_map_of_mem hp))))
    rw [Ax.units]; omega
  · apply map_bound z.slots
    intro i _
    have := z.body i
    simp only [Ax.units,flag,C.units]
    omega

theorem uniform_cost : cost (uniform s m) ≤ n*(n*40+n*40) := by
  apply loop_bound z.names
  intro a _
  rw [total_append]
  apply Nat.add_le_add
  · apply map_bound z.names
    intro b _
    simp [globalAt,tag,Ax.units,C.units]
  · apply map_bound z.slots
    intro i _
    simp [globalAt,tag,flag,Ax.units,C.units]

theorem demand_cost : cost (demands t) ≤ n*(10+3*n+n*40+n*40) := by
  apply loop_bound z.slots
  intro i _
  simp only [demand,total_append]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · have := z.body i
      simp only [total_cons,total_nil,Ax.units,C.units,flag]; omega
    · apply loop_bound z.names
      exact fun a _ => carry_cost _ _ (Nat.le_refl 5)
  · apply loop_bound z.slots
    exact fun j _ => carry_cost _ _ (Nat.le_refl 5)

theorem wanted_cost (cs : List (Plain s m)) (h : cs.length ≤ n)
    (e : ∀ c ∈ cs, c ∈ t.task.roots) : (wanted cs).units ≤ 10+n*(5+3*n) := by
  have b : (C.every (cs.map fun c => C.some (.fwd .zone) (translate c))).units ≤
      1+n*(1+(4+3*n)) := by
    apply every_bound h
    intro c hc
    exact Nat.add_le_add_left (z.root c (e c hc)) _
  rw [← Nat.add_assoc 1 4,show 1+4=5 from rfl] at b
  simp only [wanted,Ax.units,C.units,centre]
  omega

theorem pack_size : cost (pack t) ≤ packCost n := by
  simp only [cost,pack,packCost,total_append,total_cons,total_nil,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z.layout z.data) z.keys_cost)
    (map_bound z.roles z.roleLaw)) z.sub_cost) z.uniform_cost) z.demand_cost)
    (Nat.add_le_add (z.wanted_cost _ z.here (fun _ => t.task.here_mem))
      (Nat.add_le_add (z.wanted_cost _ z.there (fun _ => t.task.there_mem)) (Nat.le_refl 7)))

end Limits

theorem packPolynomial : Polynomial packCost := by
  unfold packCost layoutCost dataCost keyCost
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

def output (n : Nat) := packCost (3+3*(2*n+n*(2*n)))

theorem outputPolynomial : Polynomial output :=
  packPolynomial.comp (.add (.const _) (.mul (.const _) flatPoly))

theorem reduce_size (q : Input s) : cost (reduce q) ≤ output q.size :=
  Nat.le_trans (limits (compile q)).pack_size
    (packPolynomial.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ (compile_bound q)) _))

end ModalDL.Target
