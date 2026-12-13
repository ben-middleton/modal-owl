import ModalDL.Automaton.Padding
import ModalDL.Regex.Size

namespace ModalDL.Regex
open Time DL Roles
variable {A : Type} (f : A → D)

namespace E

def code : E A → D
  | .empty => Enc.leaf 0
  | .eps => Enc.leaf 1
  | .lit a => Enc.leaf 2 (f a)
  | .alt x y => D.node (.tag 3) (code x) (code y)
  | .seq x y => D.node (.tag 4) (code x) (code y)
  | .star x => Enc.unary 5 (.num 0) (code x)

theorem union_chain (xs : List (E A)) :
    D.chain (.tag 3) (Enc.leaf 0) (xs.map (code f)) = code f (union xs) := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    rw [List.map_cons,D.chain,h]
    rfl

theorem word_chain (z : A → E A) (xs : List A) :
    D.chain (.tag 4) (Enc.leaf 1) (xs.map fun a => code f (z a)) = code f (word z xs) := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    rw [List.map_cons,D.chain,h]
    rfl

theorem code_mass {n} (h : ∀ a, (f a).mass ≤ n) (e : E A) :
    (e.code f).mass ≤ e.size * (12+n) := by
  have h₀ := Nat.log2_le_self 0
  have h₁ := Nat.log2_le_self 1
  have h₂ := Nat.log2_le_self 2
  have h₃ := Nat.log2_le_self 3
  have h₄ := Nat.log2_le_self 4
  have h₅ := Nat.log2_le_self 5
  induction e with
  | lit a =>
    have := h a
    simp only [code,size,Enc.leaf,D.node,D.tag,D.mass,Nat.one_mul]; omega
  | _ =>
    simp only [code,size,Enc.leaf,Enc.unary,D.node,D.tag,D.mass,Nat.add_mul,Nat.one_mul]
    omega

def table (e : E A) := D.seq (Enc.arc f id) e.graph

theorem link_cost (g : D → D) (h : ∀ x, (g x).mass ≤ 2+x.mass) (a : Arc D A) :
    (Enc.arc f id (rename g a)).mass ≤ 4+(Enc.arc f id a).mass := by
  have := h a.src
  have := h a.dst
  simp only [rename,Enc.arc,D.mass,id_eq]
  omega

theorem wire_cost {p q : D} (hp : p.mass ≤ 3) (hq : q.mass ≤ 3) :
    (Enc.arc f id (wire p q)).mass ≤ 9 := by
  simp only [Enc.arc,wire,Enc.symbol,D.mass,id_eq,Nat.log2_zero]; omega

theorem arc_cost {n} (h : ∀ a, (f a).mass ≤ n) (e : E A) :
    ∀ a ∈ e.graph, (Enc.arc f id a).mass ≤ 9+n+4*e.size := by
  have log : Nat.log2 1 = 0 := Nat.log2_two_pow (n:=0)
  have z : start.mass ≤ 3 := by simp [start,D.mass]
  have o : stop.mass ≤ 3 := by simp [stop,D.mass,log]
  have ll : ∀ x, (L x).mass ≤ 2+x.mass := by simp [L,R,D.tag,D.mass,log]
  have lr : ∀ x, (R x).mass ≤ 2+x.mass := by simp [L,R,D.tag,D.mass,log]
  have ls : (L start).mass ≤ 3 := by simp [L,start,D.tag,D.mass]
  have rs : (R start).mass ≤ 3 := by simp [R,start,D.tag,D.mass,log]
  have le : (L stop).mass ≤ 3 := by simp [L,stop,D.tag,D.mass,log]
  have re : (R stop).mass ≤ 3 := by simp [R,stop,D.tag,D.mass,log]
  induction e with
  | empty => simp [graph]
  | eps =>
    rw [graph,List.forall_mem_singleton]
    exact Nat.le_trans (wire_cost f z o) (by omega)
  | lit a =>
    have := h a
    have := Nat.log2_le_self 1
    simp only [graph,List.forall_mem_singleton,Enc.arc,Enc.symbol,id_eq,start,stop,
      D.mass,D.tag,Nat.log2_zero]; omega
  | alt x y ih jh | seq x y ih jh =>
    simp only [graph,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,List.forall_mem_map,size]
    refine ⟨?_,?_,?_⟩
    · repeat' first | apply And.intro | exact Nat.le_trans (wire_cost f (by assumption) (by assumption)) (by omega)
    · intro a ha
      exact Nat.le_trans (link_cost f L ll a) (by have := ih a ha; omega)
    · intro a ha
      exact Nat.le_trans (link_cost f R lr a) (by have := jh a ha; omega)
  | star x ih =>
    simp only [graph,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,List.forall_mem_map,size]
    refine ⟨?_,?_⟩
    · repeat' first | apply And.intro | exact Nat.le_trans (wire_cost f (by assumption) (by assumption)) (by omega)
    · intro a ha
      exact Nat.le_trans (link_cost f L ll a) (by have := ih a ha; omega)

def space (n : Nat) := 1+4*n+4*n*(9+n+4*n)

theorem space_poly : Polynomial space := by
  unfold space
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

theorem table_cost {n} (h : ∀ a, (f a).mass ≤ n) (e : E A) (k : e.size ≤ n) :
    (e.table f).mass ≤ space n :=
  D.seq_bound _ (Nat.le_trans e.graph_bound (Nat.mul_le_mul_left _ k))
    (fun a ha => Nat.le_trans (arc_cost f h e a ha) (by omega))

end E
end ModalDL.Regex
