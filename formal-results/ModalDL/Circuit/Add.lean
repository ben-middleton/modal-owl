import ModalDL.Circuit.Binary

namespace ModalDL.Circuit
open Time

theorem Fast.boolean {I} {x : I → Word} {a b c : I → Bool}
    (f : Bool → Bool → Bool → Bool) (g : Fast x (signal a)) (h : Fast x (signal b))
    (k : Fast x (signal c)) : Fast x (signal fun i => f (a i) (b i) (c i)) := by
  have unary (p : Bool → Bool) : Fast x (signal fun i => p (c i)) :=
    (k.iteBit (Fast.const _ [p true]) (Fast.const _ [p false])).congr fun i =>
      by simp only [signal]; cases c i <;> rfl
  have one (u : Bool) : Fast x (signal fun i => f u (b i) (c i)) :=
    (h.iteBit (unary (f u true)) (unary (f u false))).congr fun i =>
      by simp only [signal]; cases b i <;> rfl
  exact (g.iteBit (one true) (one false)).congr fun i => by simp only [signal]; cases a i <;> rfl

namespace Addition
structure State where
  a : Nat
  b : Nat
  c : Bool
  w : Word

def code (s : State) := pair (bin s.a) (pair (bin s.b) (s.c::s.w))
def goal (s : State) := s.w ++ bin (s.a+s.b+val s.c)
def sum (a b c : Bool) := val a+val b+val c
def carry (a b c : Bool) := decide (2 ≤ sum a b c)
def digit (a b c : Bool) := low (sum a b c)
def next (s : State) : State :=
  ⟨s.a/2,s.b/2,carry (low s.a) (low s.b) s.c,s.w++[digit (low s.a) (low s.b) s.c]⟩
def step (s : State) :=
  if decide (s.a=0) && decide (s.b=0) then
    false :: (s.w ++ if s.c then [true] else [])
  else true :: code (next s)

theorem step_fast : Fast code step := by
  have l : Fast code (fun s => bin s.a) := Fast.first
  have v : Fast code (fun s => pair (bin s.b) (s.c::s.w)) := Fast.second
  have r : Fast code (fun s => bin s.b) := v.left
  have w : Fast code (fun s => s.c::s.w) := v.right
  have c := w.bit
  exact (l.zero.and r.zero).cond
    ((w.uncons.append (c.cond (Fast.const _ [true]) (Fast.const _ []))).cons false)
    ((l.half.pair (r.half.pair ((Fast.boolean carry l.lowBit r.lowBit c).prefixBit
      (w.uncons.append (Fast.boolean digit l.lowBit r.lowBit c))))).cons true)

theorem carry_eq (a b c) : val (carry (low a) (low b) c)=(a%2+b%2+val c)/2 := by
  have e : val c≤1 := by cases c <;> decide
  unfold carry sum
  rw [norm,norm]
  simp only [val,decide_eq_true_eq]
  unfold val at e
  split <;> split <;> omega

theorem digit_eq (a b c) : digit (low a) (low b) c=low (a+b+val c) := by
  rw [digit,sum,norm,norm,low,low]
  congr 2
  omega

theorem correct : Fast code goal := by
  apply step_fast.shorter
  rintro ⟨a,b,c,w⟩
  by_cases h : a=0 ∧ b=0
  · obtain ⟨rfl,rfl⟩ := h
    have one : bin 1=[true] := by simpa [val] using shifted 0 true
    left; cases c <;> simp [step,goal,val,one]
  refine .inr ⟨next ⟨a,b,c,w⟩,by simp [step,h],?_,?_⟩
  · have e : a+b+val c≠0 := by omega
    have k : (a+b+val c)/2=a/2+b/2+val (carry (low a) (low b) c) := by rw [carry_eq]; omega
    simp only [goal,next,List.append_assoc,List.cons_append,List.nil_append,digit_eq]
    rw [bin_cons e,k]
  · simp only [code,next,pair_length,List.length_append,List.length_cons,List.length_nil]
    have g := bin_mono (show a/2≤a by omega)
    have j := bin_mono (show b/2≤b by omega)
    by_cases w : a=0
    · have := half_length (show b≠0 by omega); omega
    · have := half_length w; omega

end Addition

theorem Fast.plus {I} {x : I → Word} {a b : I → Nat}
    (g : Fast x (fun i => bin (a i))) (h : Fast x (fun i => bin (b i))) :
    Fast x (fun i => bin (a i+b i)) :=
  (g.pair (h.pair (Fast.const _ [false]))).trans
    (Addition.correct.pre (fun i => ⟨a i,b i,false,[]⟩))

end ModalDL.Circuit
