import ModalDL.Circuit.Descend

namespace ModalDL.Circuit
open Time
variable {I : Type} {x y z : I → Word}

namespace Fast

theorem head (g : Fast x y) : Fast x (signal (fun i => (y i).head?.getD false)) := by
  apply g.observe top
  intro i a b c; cases y i <;> rfl

theorem tail (g : Fast x y) : Fast x (fun i => (y i).tail) := by
  apply g.isCons.split
  · let f (j : {i // (!(y i).isEmpty)=true}) := j.val
    have e : Fast (fun j => x (f j)) (fun j => (y (f j)).head?.getD false :: (y (f j)).tail) := by
      apply (g.pre f).congr
      intro j
      have t := j.property
      unfold f
      cases k : y j.val <;> simp [k] at *
    exact e.uncons
  · apply (g.pre Subtype.val).congr
    intro j; simp [show y j.val=[] by simpa using j.property]

end Fast

def tuple (p : Word × Word) := pair p.1 p.2
def compare (p : Word × Word) : Word :=
  if !p.1.isEmpty && !p.2.isEmpty then
    if p.1.head?.getD false == p.2.head?.getD false then
      true :: pair p.1.tail p.2.tail
    else [false,false]
  else [false,(!p.1.isEmpty) == (!p.2.isEmpty)]

theorem comparison : Fast tuple (signal fun i => i.1==i.2) := by
  have l : Fast tuple Prod.fst := Fast.first
  have r : Fast tuple Prod.snd := Fast.second
  have c : Fast tuple compare :=
    (l.isCons.and r.isCons).cond
      ((l.head.eqBit r.head).cond ((l.tail.pair r.tail).cons true) (Fast.const _ [false,false]))
      ((l.isCons.eqBit r.isCons).cons false)
  apply c.shorter
  rintro ⟨_|⟨u,a⟩,_|⟨v,b⟩⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  cases u <;> cases v
  · exact .inr ⟨(a,b),rfl,by simp [signal],by simp [tuple]; omega⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨(a,b),rfl,by simp [signal],by simp [tuple]; omega⟩

theorem Fast.eq (g : Fast x y) (h : Fast x z) : Fast x (signal fun i => y i==z i) :=
  (g.pair h).trans (comparison.pre fun i => (y i,z i))

def unary (n : Nat) := List.replicate n false
@[simp] theorem unary_length (n) : (unary n).length=n := by simp [unary]
@[simp] theorem unary_succ (n) : unary (n+1) = false::unary n := by simp [unary,List.replicate_succ]
@[simp] theorem unary_add (a b) : unary (a+b)=unary a++unary b := by
  induction a with
  | zero => simp [unary]
  | succ i ih => rw [Nat.succ_add,unary_succ,unary_succ,ih,List.cons_append]

def tallyStep (p : Word × Word) :=
  if !p.1.isEmpty then true :: pair p.1.tail (false::p.2) else false::p.2

theorem tally : Fast tuple (fun i => unary i.1.length ++ i.2) := by
  have l : Fast tuple Prod.fst := Fast.first
  have r : Fast tuple Prod.snd := Fast.second
  have c : Fast tuple tallyStep :=
    l.isCons.cond ((l.tail.pair (r.cons false)).cons true) (r.cons false)
  apply c.shorter
  rintro ⟨_|⟨u,a⟩,b⟩
  · exact .inl rfl
  · exact .inr ⟨(a,false::b),rfl,by
      change unary (a.length+1)++b = _
      rw [unary_add,List.append_assoc]; rfl,by simp [tuple]; omega⟩

theorem Fast.length (g : Fast x y) : Fast x (fun i => unary (y i).length) :=
  ((g.pair (Fast.const _ [])).trans (tally.pre (fun i => (y i,[])))).congr (by simp)

end ModalDL.Circuit
