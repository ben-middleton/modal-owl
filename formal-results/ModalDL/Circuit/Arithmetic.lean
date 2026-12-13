import ModalDL.Circuit.Add

namespace ModalDL.Circuit
open Time
variable {I : Type} {x : I → Word} {a b : I → Nat}

namespace Ordering
def code (p : Nat × Nat) := pair (bin p.1) (bin p.2)
def step (p : Nat × Nat) :=
  if decide (p.1/2=p.2/2) then [false, !low p.1 || low p.2]
  else true :: code (p.1/2,p.2/2)

theorem correct : Fast code (signal fun p => decide (p.1 ≤ p.2)) := by
  have l : Fast code (fun p => bin p.1) := Fast.first
  have r : Fast code (fun p => bin p.2) := Fast.second
  have c : Fast code step :=
    (l.half.eqNat r.half).cond ((l.lowBit.not.or r.lowBit).cons false) ((l.half.pair r.half).cons true)
  apply c.shorter
  rintro ⟨u,v⟩
  by_cases h : u/2=v/2
  · left
    simp only [step,decide_eq_true_eq,h,if_true,signal,List.cons.injEq,and_true,true_and]
    apply Bool.eq_iff_iff.mpr
    simp [low]
    omega
  refine .inr ⟨(u/2,v/2),by simp [step,h],?_,?_⟩
  · simp only [signal,List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; omega
  · simp only [code,pair_length]
    have := bin_mono (show u/2≤u by omega)
    have := bin_mono (show v/2≤v by omega)
    by_cases k : u=0
    · have := half_length (show v≠0 by omega); omega
    · have := half_length k; omega
end Ordering

theorem Fast.le (g : Fast x (fun i => bin (a i))) (h : Fast x (fun i => bin (b i))) :
    Fast x (signal fun i => decide (a i≤b i)) :=
  (g.pair h).trans (Ordering.correct.pre fun i => (a i,b i))

namespace Multiply
structure State where
  n : Nat
  m : Nat
  a : Nat

def code (s : State) := pair (bin s.n) (pair (bin s.m) (bin s.a))
def value (s : State) := s.a+s.n*s.m
def next (s : State) : State := ⟨s.n/2,2*s.m,s.a+(if low s.n then s.m else 0)⟩
def step (s : State) := if s.n=0 then false::bin s.a else true::code (next s)
def room (s : State) := 2*(bin s.n).length+2*(bin s.m).length+2+(bin (value s)).length

theorem value_next (s) : value s = value (next s) := by
  have e : (if low s.n then s.m else 0) = s.n%2*s.m := by
    rw [← norm]
    cases low s.n <;> simp [val]
  simp only [next,value,e,← Nat.mul_assoc,Nat.add_assoc,← Nat.add_mul]
  rw [show s.n%2+s.n/2*2=s.n by omega]

theorem correct : Fast code (fun s => bin (value s)) := by
  have n : Fast code (fun s => bin s.n) := Fast.first
  have r : Fast code (fun s => pair (bin s.m) (bin s.a)) := Fast.second
  have m : Fast code (fun s => bin s.m) := r.left
  have a : Fast code (fun s => bin s.a) := r.right
  have k : Fast code (fun s => bin (if low s.n then s.m else 0)) :=
    (n.lowBit.cond m (Fast.const _ (bin 0))).congr fun i => by split <;> rfl
  have c : Fast code step := (n.zero.cond (a.cons false)
    ((n.half.pair (m.double.pair (a.plus k))).cons true)).congr fun i => by
      simp only [step,decide_eq_true_eq]; rfl
  apply c.descend (fun s => (bin s.n).length) room .var
    (.add (.mul (.const 2) .var) (.const 4))
  · intro s
    have := bin_mul s.n s.m
    have := bin_add s.a (s.n*s.m)
    have := bin_mono (show s.a ≤ s.a+s.n*s.m by omega)
    simp only [room,code,pair_length,value,id_eq]; omega
  intro s
  by_cases g : s.n=0
  · left; simp [step,g,value]
  refine .inr ⟨next s, by simp [step,g],congrArg _ (value_next s),?_,?_⟩
  · have := half_length g; simp only [next]; omega
  · unfold room
    rw [← value_next]
    have := half_length g
    have := dbl_length s.m
    simp only [next]; omega

end Multiply

theorem Fast.times (g : Fast x (fun i => bin (a i))) (h : Fast x (fun i => bin (b i))) :
    Fast x (fun i => bin (a i*b i)) :=
  ((g.pair (h.pair (Fast.const _ (bin 0)))).trans
    (Multiply.correct.pre fun i => ⟨a i,b i,0⟩)).congr fun i => by simp [Multiply.value]

end ModalDL.Circuit
