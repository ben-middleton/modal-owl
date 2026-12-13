import ModalDL.Units

namespace ModalDL.Target
open DL Address
variable {s : Sig} {m n : Nat} {t : Flat s m}

/-- Polynomial expressions follow the nesting of the compiler loops. -/
def layoutCost (n : Nat) :=
  60 + 10*n + n*(60+n*40) + n*60 + n*(n*40)

def dataCost (n : Nat) :=
  n*(20+n) + n*(n*(20+n) + n*(110+10*n)) +
    n*(n*n)*(20 + n*(n*(20+n) + n*(100+10*n)))

def keyCost (n : Nat) := n*(n*(n*(60+20*n+n*(2+n*30))))

def packCost (n : Nat) :=
  layoutCost n + dataCost n + keyCost n + n*(10+3*n) + (n*(5+6*n) + n*(8+3*n)) +
    n*(n*40+n*40) + n*(10+3*n+n*40+n*40) + (10+n*(5+3*n) + (10+n*(5+3*n) + 7))

theorem carry_cost (c : C s m) (r) (h : c.units ≤ 5) :
    cost (carry r c) ≤ 40 := by
  simp only [carry,cost,total_cons,total_nil,Ax.units,C.units]
  omega

namespace Limits
variable (z : Limits t n)
include z

theorem root (c) (hc : c ∈ t.task.roots) : (translate c).units ≤ 3*n :=
  Nat.le_trans (translate_bound c)
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right_of_le (t.task.root_bound c hc)) z.size))

theorem body (i) : (translate (t.body i)).units ≤ 3*n :=
  Nat.le_trans (translate_bound _) (Nat.mul_le_mul_left _ (Nat.le_trans (t.body_bound i) z.size))

theorem width (k) (hk : k ∈ t.task.keys) : k.width ≤ n := by
  have := total_member Key.width hk
  have := z.size
  unfold Flat.size Task.size Task.structureSize at this
  omega

theorem digit (i : Digit s m) : cost (digitRules i) ≤ 60+n*40 := by
  rw [digitRules,cost,total_append]
  apply Nat.add_le_add
  · simp [total,Ax.units,C.units,Target.digit,centre]
  · apply loop_bound (Nat.le_trans (List.length_filter_le ..) z.columns)
    exact fun _ _ => carry_cost _ _ (Nat.le_refl 5)

theorem layout : cost (Target.layout s m) ≤ layoutCost n := by
  simp only [layoutCost,Target.layout,cost,total_append]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (loop_bound z.columns
    (fun i _ => z.digit i))) ?_) ?_
  · have h : (C.every ((Address.columns s.names m).map fun i => (Target.digit i).neg)).units ≤
        1 + n * (1+6) := every_bound z.columns (fun _ _ => Nat.le_refl 6)
    simp only [total_cons,total_nil,Ax.units,C.units,first,centre,List.length_cons,List.length_nil]
    omega
  · apply loop_bound z.people
    intro a _
    simp [nameRules,tag,centre,Ax.units,C.units]
  · apply loop_bound z.aligned
    intro r _
    apply loop_bound z.columns
    exact fun i _ => carry_cost _ _ (Nat.le_refl 5)

theorem dataLaws (F : P s → Data s) (h : ∀ p, dataWidth (F p) = 8) :
    cost (m:=m) (t.task.datas.map (dataLaw F)) ≤ n*(20+n) := by
  apply map_bound z.datas
  intro a ha
  have b := total_member DataLaw.units ha
  have top := z.size
  unfold Flat.size Task.size Task.structureSize at top
  cases a <;> simp only [dataLaw,Ax.units,h,DataLaw.units] at * <;> omega

theorem pools (a : Fin s.names) :
    cost (m:=m) ((observed t).flatMap (sampleRules a)) ≤ n*(110+10*n) := by
  apply loop_bound z.tests
  intro u hu
  have h := Nat.le_trans (observed_extra t u hu) z.size
  have := succ_log u.k
  simp only [sampleRules,total_cons,total_nil,Ax.units,C.units,ask,sample,centre,
    stored_width,main_width]
  simp only [dataWidth,extra] at *
  omega

theorem parts (g : Guard s) (a : Fin s.names) :
    cost (m:=m) ((observed t).flatMap (shadowRules g a)) ≤ n*(100+10*n) := by
  apply loop_bound z.tests
  intro u hu
  have h := Nat.le_trans (observed_extra t u hu) z.size
  simp only [shadowRules,total_cons,total_nil,Ax.units,C.units,ask,sample,samplePart,enabled,
    stored_width,shadow_width]
  simp only [dataWidth,extra] at *
  omega

theorem data : cost (dataRules t) ≤ dataCost n := by
  simp only [dataRules,dataCost,cost,total_append]
  refine Nat.add_le_add (Nat.add_le_add (z.dataLaws main main_width) ?_) ?_
  · apply loop_bound z.names
    intro a _
    rw [total_append]
    exact Nat.add_le_add (z.dataLaws (stored a) (stored_width a)) (z.pools a)
  · apply loop_bound z.guards
    intro g _
    rw [total_append]
    apply Nat.add_le_add
    · simp [Ax.units]
    · apply loop_bound z.names
      intro a _
      rw [total_append]
      exact Nat.add_le_add (z.dataLaws (shadow g a) (shadow_width g a)) (z.parts g a)

theorem shared_size (a b : Fin s.names) (r : Role s) :
    (shared (m:=m) a b r).units ≤ 1+n*30 := by
  unfold shared
  apply any_bound (k:=29) z.names
  intro i _
  simp [via,tag,C.units]

theorem key (k) (hk : k ∈ t.task.keys) (a b) :
    (keyRule k a b).units ≤ 60+20*n+n*(2+n*30) := by
  have h := z.root k.cls (List.mem_append_right _ (List.mem_map_of_mem hk))
  have w := z.width k hk
  unfold Key.width at w
  have obj : (C.every (k.obj.map (shared (m:=m) a b))).units ≤
      1+n*(1+(1+n*30)) :=
    every_bound (by omega) (fun r _ => z.shared_size a b r)
  have dat : (C.any (k.dat.map fun p => enabled (m:=m) ⟨a,b,p⟩)).units ≤ 1+n*(1+5) :=
    any_bound (by omega) (fun p _ => Nat.le_refl 5)
  simp only [keyRule,Ax.units,C.units,via,centre,tag]
  rw [← Nat.add_assoc 1 1 (n*30),show 1+1=2 from rfl] at obj
  omega

theorem keys_cost : cost (keyRules t) ≤ keyCost n := by
  exact loop_bound z.keys (fun k h => loop_bound z.names fun a _ =>
    map_bound z.names (fun b _ => z.key k h a b))

end Limits
end ModalDL.Target
