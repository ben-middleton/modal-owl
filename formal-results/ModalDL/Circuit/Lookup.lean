import ModalDL.Circuit.Lists

namespace ModalDL.Circuit
open Time

namespace Lookup
structure State where
  l : D
  n : Nat
  k : Nat

def code (s : State) := pair s.l.word (pair (bin s.n) (bin s.k))
def goal (s : State) := (s.l.list[s.n-s.k]?.getD (.num 0)).word
def next (s : State) : State := ⟨s.l.right,s.n,s.k+1⟩
def step (s : State) :=
  if shape s.l then
    if decide (s.n≤s.k) then false::s.l.left.word else true::code (next s)
  else false::(D.num 0).word

theorem correct : Fast code goal := by
  have l : Fast code (fun s => s.l.word) := Fast.first
  have r : Fast code (fun s => pair (bin s.n) (bin s.k)) := Fast.second
  have n : Fast code (fun s => bin s.n) := r.left
  have k : Fast code (fun s => bin s.k) := r.right
  have h : Fast code step :=
    l.isPair.cond ((n.le k).cond (l.leftD.cons false)
      ((l.rightD.pair (n.pair k.inc)).cons true)) ((Fast.nil _).cons false)
  apply h.shorter
  rintro ⟨⟨n⟩|⟨a,b⟩,t,i⟩
  · left; simp [goal,step,shape,D.list]
  by_cases e : t≤i
  · left; simp [goal,step,shape,D.list,e,Nat.sub_eq_zero_of_le e]
  refine .inr ⟨⟨b,t,i+1⟩,by simp [step,shape,e,next],?_,?_⟩
  · simp only [goal,D.list,show t-i=t-(i+1)+1 by omega,List.getElem?_cons_succ]
  · simp only [code,D.word,List.length_cons,List.length_append,pair_length]
    have := inc_length i; omega
end Lookup

theorem Fast.lookup {I : Type} {x : I → Word} {a : I → D} {n : I → Nat}
    (l : Fast x (fun i => (a i).word)) (k : Fast x (fun i => bin (n i))) :
    Fast x (fun i => ((a i).list[n i]?.getD (.num 0)).word) :=
  (l.pair (k.pair (Fast.const _ (bin 0)))).trans
    (Lookup.correct.pre fun i => ⟨a i,n i,0⟩)

namespace Serialize

def code (s : Word × Word) := pair (pair (pair s.1 []) []) s.2
def step (s : Word × Word) :=
  if !s.1.isEmpty then true::code (s.1.tail,s.2++true::(switch (s.1.head?.getD false)).word)
  else false::(s.2++(D.num 0).word)
def goal (s : Word × Word) := s.2++(D.seq switch s.1).word

theorem correct : Fast code goal := by
  have v : Fast code (fun s => pair (pair s.1 []) []) := Fast.first
  have l : Fast code (fun s => s.1) := v.left.left
  have r : Fast code (fun s => s.2) := Fast.second
  have x : Fast code (fun s => (switch (s.1.head?.getD false)).word) :=
    (l.head.cond (Fast.constantD _ (.num 1)) (Fast.nil _)).congr fun s => by
      cases s.1.head?.getD false <;> rfl
  have h : Fast code step := l.isCons.cond
    ((((l.tail.pair (Fast.const _ [])).pair (Fast.const _ [])).pair
      (r.append (x.cons true))).cons true) ((r.append (Fast.nil _)).cons false)
  apply h.shorter
  rintro ⟨_|⟨b,w⟩,a⟩
  · left; rfl
  refine .inr ⟨(w,a++true::(switch b).word),rfl,?_,?_⟩
  · simp [goal,D.seq,D.word]
  · have u := (switch b).word_size
    rw [D.switch_mass] at u
    simp only [code,pair_length,List.length_append,List.length_cons,List.length_nil]
    omega

end Serialize

theorem Fast.serialize {I : Type} {x w : I → Word} (g : Fast x w) :
    Fast x (fun i => (D.seq switch (w i)).word) :=
  (((g.pair (Fast.const _ [])).pair (Fast.const _ [])).pair (Fast.const _ [])).trans
    (Serialize.correct.pre fun i => (w i,[]))

end ModalDL.Circuit
