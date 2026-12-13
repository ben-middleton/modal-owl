import ModalDL.Circuit.Unary

/-! Reading one complete tree from the front of a string. A pending
counter records how many subtrees remain. The leading string is
delimited three times in the loop state, so that consuming even one
bit saves more space than the possible growth of both counters and
the copy of the consumed prefix. -/
namespace ModalDL.Circuit
open Time DL

theorem mass_word (x : D) : x.mass ≤ x.word.length := by
  induction x <;> simp only [D.word,D.mass,D.digits,List.length_cons,List.length_append,
    D.wire_length,List.length_map,List.length_range] <;> omega

namespace Read

structure State where
  xs : List D
  tail : Word
  acc : Word
  m : Nat

def stream (s : State) := s.xs.flatMap D.word ++ s.tail
def code (s : State) :=
  pair (pair (pair (stream s) (unary s.xs.length)) (unary s.m)) s.acc
def out (w r : Word) (m : Nat) := pair (pair w r) (unary m)
def goal (s : State) := out (s.acc ++ s.xs.flatMap D.word) s.tail (s.m+total D.mass s.xs)
def next (s : State) : State :=
  match s.xs with
  | [] => s
  | .pair a b::xs => ⟨a::b::xs,s.tail,s.acc++[true],s.m+1⟩
  | .num n::xs => ⟨xs,s.tail,s.acc++(D.num n).word,s.m+(D.num n).mass⟩
def step (s : State) := if s.xs.isEmpty then false :: goal s else true :: code (next s)

def empty (s : State) : State := {s with xs := []}
def full (v : D × State) : State := {v.2 with xs := v.1::v.2.xs}
def one (v : (D × D) × State) := full (.pair v.1.1 v.1.2,v.2)
def num (v : Nat × State) := full (.num v.1,v.2)

variable {I : Type}
theorem head (f : I → State) : Fast (fun i => code (f i)) (fun i => stream (f i)) :=
  ((Fast.first).left).left
theorem count (f : I → State) :
    Fast (fun i => code (f i)) (fun i => unary (f i).xs.length) :=
  ((Fast.first).left).right
theorem size (f : I → State) : Fast (fun i => code (f i)) (fun i => unary (f i).m) :=
  Fast.first.right
theorem seen (f : I → State) : Fast (fun i => code (f i)) (fun i => (f i).acc) :=
  Fast.second

theorem on_pair : Fast (fun i => code (one i)) (fun i => step (one i)) := by
  have h : Fast (fun i => code (one i)) (fun i => true::stream (next (one i))) :=
    (head one).congr fun i => by simp [stream,one,full,next,D.word]
  exact (((h.uncons.pair ((count one).cons false)).pair
    ((size one).cons false)).pair
    ((seen one).append (Fast.const _ [true]))).cons true |>.congr fun i => by
      simp [step,one,full,next,code]

theorem on_num : Fast (fun i => code (num i)) (fun i => step (num i)) := by
  have h : Fast (fun i => code (num i))
      (fun i => false::pair (D.digits i.1) (stream (next (num i)))) :=
    (head num).congr fun i => by simp [stream,num,full,next,D.word,pair]
  have t := h.uncons
  have n : Fast (fun i => code (num i)) (fun i => (D.num i.1).word) :=
    (t.left.pair (Fast.const _ [])).cons false |>.congr fun i => by simp [D.word,pair]
  have d : Fast (fun i => code (num i)) (fun i => unary (D.num i.1).mass) :=
    t.left.length.congr fun i => by simp [D.digits,D.mass,Nat.add_comm]
  have p : Fast (fun i => code (num i)) (fun i => unary i.2.xs.length) :=
    (count num).tail.congr fun i => by simp [num,full]
  exact (((t.right.pair p).pair ((size num).append d)).pair ((seen num).append n)).cons true
    |>.congr fun i => by simp [step,num,full,next,code,unary_add]

theorem step_fast : Fast code step := by
  have t : Fast code (signal fun s => !s.xs.isEmpty) :=
    (count id).isCons.congr fun s => by cases e : s.xs <;> simp [signal,e,unary]
  apply t.casesOn (empty:=empty) (full:=full)
  · intro s e; exact ⟨s,by simp [empty,← e]⟩
  · intro s a xs e; exact ⟨(a,{s with xs:=xs}),by simp [full,← e]⟩
  · exact (((seen empty).pair (head empty)).pair (size empty)).cons false
      |>.congr fun i => by simp [step,goal,out,stream,empty]
  · apply (head full).head.branch
      (fun v : (D × D) × State => (D.pair v.1.1 v.1.2,v.2))
      (fun v : Nat × State => (D.num v.1,v.2))
    · rintro ⟨_|⟨a,b⟩,s⟩ k
      · simp [stream,full,D.word] at k
      exact ⟨((a,b),s),rfl⟩
    · rintro ⟨⟨n⟩|_,s⟩ k
      · exact ⟨(n,s),rfl⟩
      simp [stream,full,D.word] at k
    exact on_pair
    exact on_num

theorem correct : Fast code goal := by
  apply step_fast.shorter
  intro s
  cases e : s.xs with
  | nil => exact .inl (by simp [step,e])
  | cons a xs =>
    refine .inr ⟨next s, by simp [step,e],?_,?_⟩
    · cases a <;> simp [goal,next,e,D.word,total_cons,Nat.add_assoc,D.mass]
    · cases a <;> simp only [code,next,e,stream,pair_length,unary_length,List.flatMap_cons,
        List.length_cons,List.length_nil,List.length_append,D.word,D.digits,D.wire_length,
        List.length_map,List.length_range,D.mass] <;> omega

end Read

variable {I : Type} {x r : I → Word} {a : I → D}

theorem Fast.readD (g : Fast x (fun i => (a i).word++r i)) :
    Fast x (fun i => Read.out (a i).word (r i) (a i).mass) := by
  have init := (((g.pair (Fast.const _ (unary 1))).pair (Fast.const _ (unary 0))).pair (Fast.const _ []))
  exact (init.trans ((Read.correct.pre (fun i => ⟨[a i],r i,[],0⟩)).input fun i =>
    by simp [Read.code,Read.stream])).congr fun i => by simp [Read.goal]

end ModalDL.Circuit
