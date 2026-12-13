import ModalDL.BatchProfile

/-! The index of an old class can itself be a large binary numeral.
Pairing it with a component number increases its width additively. -/
namespace ModalDL.Lower.Batch
open DL Roles
variable (b : Batch)

theorem log_bound (i) (x) :
    (b.privateName i x).log2 ≤ x.log2+3+b.size := by
  by_cases h : b.privateName i x = 0
  · rw [h]; have := Nat.log2_le_self 0; omega
  apply Nat.le_of_lt
  rw [Nat.log2_lt h,Nat.pow_add]
  have k : x+3 ≤ 2^(x.log2+3) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    have := Nat.lt_log2_self (n:=x)
    omega
  exact Nat.lt_of_lt_of_le (b.code_lt i (x+2)) (Nat.mul_le_mul k
    (Nat.le_trans b.count_bound (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem embed_size (i) (c : Concept (b.item i).sig) :
    ((b.symbols i).embed c).units ≤ (4+b.size)*c.units := by
  induction c with
  | atom a =>
    have z := b.log_bound i a
    change 2+(b.privateName i a).log2 ≤ (4+b.size)*(2+a.log2)
    rw [Nat.mul_add,Nat.add_mul _ _ a.log2]; omega
  | ge k _ _ ih =>
    have := Nat.le_mul_of_pos_left k.log2 (show 0 < 4+b.size by omega)
    simp only [Map.embed,Term.units,Concept.units,Nat.mul_add]
    omega
  | _ =>
    simp only [Map.embed,Term.units,Concept.units,Nat.mul_add,Nat.mul_one] <;>
      omega

theorem yes_size (i) : (b.G i).units ≤ 2+b.size := by
  have k := b.count_bound
  have := Nat.log2_le_self i.val
  simp only [G,Term.units,yes,code,Nat.zero_mul,Nat.add_zero]
  omega

theorem no_size (i) : (b.H i).units ≤ 2+2*b.size := by
  have k := b.count_bound
  have := Nat.log2_le_self (i.val+b.count)
  simp only [H,Term.units,no,code,Nat.one_mul]
  omega

theorem guarded_size (i) (p : Concept (b.item i).sig × Concept (b.item i).sig) :
    weight (b.guarded i p) ≤ (7+2*b.size)*Seed.weight p := by
  have small : 1 ≤ p.1.units+p.2.units := by have := p.1.positive; omega
  have e := Nat.mul_le_mul_left (3+b.size) small
  have g := Nat.add_le_add (b.embed_size i p.1) (b.embed_size i p.2)
  rw [← Nat.mul_add] at g
  have := b.yes_size i
  simp only [guarded,weight,Term.units,Seed.weight]
  rw [show 7+2*b.size = 3+b.size+(4+b.size) by omega,Nat.add_mul (3+b.size)]
  omega

theorem gates_size (i) : total weight (b.gates i) ≤
    40+16*b.size+(4+b.size)*b.size+(7+2*b.size)*b.size := by
  have h := b.item_bound i
  unfold Seed.size at h
  have a := Nat.le_trans (b.embed_size i (b.item i).goal)
    (Nat.mul_le_mul_left (4+b.size) (show (b.item i).goal.units ≤ b.size by omega))
  have u := Nat.le_trans (total_dom _ _ (xs:=(b.item i).sub) (k:=7+2*b.size)
    (fun p _ => b.guarded_size i p))
    (Nat.mul_le_mul_left _ (show total Seed.weight (b.item i).sub ≤ b.size by omega))
  have := b.yes_size i
  have := b.no_size i
  rw [gates,total_append,total_map]
  apply Nat.add_le_add _ u
  simp only [total_cons,total_nil,weight,Term.units,Term.only]
  omega

theorem role_size (i) : total RoleLaw.units (b.rules i) ≤ b.size := by
  have h := b.item_bound i
  unfold Seed.size at h
  rw [rules,total_map]
  have e : (fun r => (renameLaw (v:=b.sig) (b.symbols i).prop r).units) =
      (@RoleLaw.units (b.item i).sig) := by
    funext r; cases r <;> simp [RoleLaw.units,renameLaw]
  rw [e]; omega

def cost (n : Nat) := 2+3*(n*n)+n*(40+16*n+(4+n)*n+(7+2*n)*n)

theorem polynomial : Polynomial cost := by
  unfold cost
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

theorem ontology_size : b.ontology.input.size ≤ cost b.size := by
  have len : (List.finRange b.count).length ≤ b.size := by
    rw [List.length_finRange]; exact b.count_bound
  have sub := loop_bound (v:=weight) (f:=b.gates) len (fun i _ => b.gates_size i)
  have rs := loop_bound (v:=RoleLaw.units) (f:=b.rules) len (fun i _ => b.role_size i)
  have sig := Nat.mul_le_mul b.width_bound b.count_bound
  rw [size_as_sum]
  simp only [ontology,Task.structureSize,Sig.size,Batch.sig,total_nil,cost]
  omega

theorem forced_size (i) : (b.force i).input.size ≤ cost b.size + (5+b.size) := by
  have h := b.ontology_size
  rw [size_as_sum] at h ⊢
  have := b.yes_size i
  simp only [force,Ontology.actual,Task.structureSize,total_cons,Term.units] at *
  omega

theorem names_length : b.names.length = 2*b.count := by
  simp [names,Nat.two_mul]

theorem no_chains (g : ∀ i, (b.item i).roles = []) : b.ontology.input.roles = [] := by
  simp [ontology,rules,g]

end ModalDL.Lower.Batch
