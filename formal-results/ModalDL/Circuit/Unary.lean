import ModalDL.Circuit.Arithmetic

namespace ModalDL.Circuit
open Time
variable {I : Type} {x : I → Word} {a b : I → Nat}

theorem inc_length (n : Nat) : (bin (n+1)).length ≤ (bin n).length+1 := by
  apply lower_bound; rw [Nat.pow_succ]; have := upper n; omega

theorem Fast.inc (h : Fast x (fun i => bin (a i))) : Fast x (fun i => bin (a i+1)) :=
  h.plus (b:=fun _ => 1) (Fast.const _ (bin 1))

namespace Count
def code (p : Nat × Nat) := pair (unary p.1) (bin p.2)
def step (p : Nat × Nat) :=
  if !(unary p.1).isEmpty then true::pair (unary p.1).tail (bin (p.2+1)) else false::bin p.2

theorem correct : Fast code (fun i => bin (i.1+i.2)) := by
  have l : Fast code (fun i => unary i.1) := Fast.first
  have r : Fast code (fun i => bin i.2) := Fast.second
  have s : Fast code step := l.isCons.cond ((l.tail.pair r.inc).cons true) (r.cons false)
  apply s.shorter
  rintro ⟨_|k,b⟩
  · left; simp [step,unary]
  refine .inr ⟨(k,b+1),by simp [step,code],?_,?_⟩
  · congr 1; omega
  · simp only [code,pair_length,unary_length]; have := inc_length b; omega
end Count

theorem Fast.fromUnary (h : Fast x (fun i => unary (a i))) : Fast x (fun i => bin (a i)) :=
  (h.pair (Fast.const _ (bin 0))).trans (Count.correct.pre (fun i => (a i,0)))

theorem Fast.log (g : Fast x (fun i => bin (a i))) : Fast x (fun i => bin (a i).log2) := by
  apply g.half.length.fromUnary.congr
  intro i
  by_cases e : a i=0
  · simp [e]
  have := half_length e
  have := width (a i) e
  congr 1; omega

namespace Clip
structure State where
  k : Nat
  n : Nat
  a : Nat
def code (s : State) := pair (unary s.k) (pair (bin s.n) (unary s.a))
def goal (s : State) := unary (min (s.k+s.a) (max s.a s.n))
def step (s : State) :=
  if !(unary s.k).isEmpty && decide (s.a+1 ≤ s.n) then
    true::pair (unary s.k).tail (pair (bin s.n) (false::unary s.a))
  else false::unary s.a

theorem correct : Fast code goal := by
  have k : Fast code (fun s => unary s.k) := Fast.first
  have r : Fast code (fun s => pair (bin s.n) (unary s.a)) := Fast.second
  have n : Fast code (fun s => bin s.n) := r.left
  have a : Fast code (fun s => unary s.a) := r.right
  have c : Fast code step := (k.isCons.and (a.fromUnary.inc.le n)).cond
      ((k.tail.pair (n.pair (a.cons false))).cons true) (a.cons false)
  apply c.shorter
  rintro ⟨_|i,m,b⟩
  · left; simp [step,goal,unary]; omega
  by_cases e : b+1≤m
  · refine .inr ⟨⟨i,m,b+1⟩,by simp [step,e,code],?_,?_⟩
    · simp only [goal]; congr 1; omega
    · simp only [code,pair_length,unary_length]; omega
  left; simp only [step,goal,decide_eq_false e,Bool.and_false,Bool.false_eq_true,if_false]
  congr 2; omega
end Clip

theorem Fast.clip (g : Fast x (fun i => bin (a i))) (h : Fast x (fun i => unary (b i))) :
    Fast x (fun i => unary (min (a i) (b i))) :=
  ((h.pair (g.pair (Fast.const _ (unary 0)))).trans
    (Clip.correct.pre fun i => ⟨b i,a i,0⟩)).congr fun i => by simp [Clip.goal,Nat.min_comm]

end ModalDL.Circuit
