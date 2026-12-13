import ModalDL.Transducer.Device
import ModalDL.Transducer.Output

/-! Tables are fixed in a program, independently of the input word.
Each entry can select a subprogram, so edits on the stacks may still
depend on the complete current configuration. -/
namespace ModalDL.Transducer
open Time Prog Stack
noncomputable section

variable {A B : Type}

def table (rows : List A) (key : A → D) (p : Prog) (f : A → Prog) : Prog :=
  rows.foldr (fun a g => test p (lit (key a)) (f a) g) (num 0)

theorem table_eval {rows : List A} {key : A → D} {p x f a}
    (inj : ∀ {i j}, key i=key j → i=j) (m : a∈rows) (h : Prog.run p x=key a) :
    (table rows key p f).run x = (f a).run x := by
  induction rows with
  | nil => contradiction
  | cons b rows ih =>
    change (test p (lit (key b)) (f b) (table rows key p f)).run x = _
    rw [run_test,h,run_lit]
    split
    · rename_i e; rw [inj e]
    · rename_i ne; exact ih (List.mem_of_ne_of_mem (fun e => ne (congrArg _ e)) m)

theorem array_eval (rows : List A) (f : A → Prog) (g : A → D) {x}
    (h : ∀ a, (f a).run x=g a) :
    (array (rows.map f)).run x = D.seq g rows := by
  induction rows with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,run_array_cons,h,ih,D.seq]

def number [Finite A] (i : A) : D := .num (Finite.number i+1)

theorem unique [Finite A] {a b : A} (e : number a=number b) : a=b :=
  Finite.inject (Nat.succ.inj (D.num.inj e))

def head [Finite A] : Option A → D
  | none => .num 0
  | some i => number i

theorem head_inj [Finite A] {i j : Option A} (e : head i=head j) : i=j := by
  cases i <;> cases j
  · rfl
  · simp [head,number] at e
  · simp [head,number] at e
  · exact congrArg some (unique e)

def pos [Finite A] (i : A) (p : Prog) := bin .get (num (Finite.number i)) p

theorem pos_eval [Finite A] {f : A → D} (i : A) {x p}
    (h : Prog.run p x = .seq f (Finite.all A)) : (pos i p).run x = f i := by
  rw [pos,run_bin,run_num,h,Op.run,D.snd,D.fst,D.number,D.list_seq,List.getElem?_map,Finite.value]
  rfl

namespace Device
variable (m : Device)

def code (z : m.Config) : D :=
  .pair (number z.1) (.seq (fun i => .seq number (z.2 i)) (Finite.all m.I))
def observe (v : m.View) : D :=
  .pair (number v.1) (.seq (fun i => head (v.2 i)) (Finite.all m.I))

theorem inject {u v} (e : m.observe u=m.observe v) : u=v := by
  have q := D.pair.inj e
  apply Prod.ext (unique q.1)
  funext i
  have w := pos_eval (x:=m.observe u) (p:=copy.right)
    (f:=fun i => head (u.2 i)) i rfl
  rw [e] at w
  exact head_inj (w.symm.trans (pos_eval (f:=fun i => head (v.2 i)) i rfl))

def tape (i : m.I) := pos i copy.right
def peek := both copy.left (array ((Finite.all m.I).map (fun i => (m.tape i).left)))

theorem tape_eval (z : m.Config) (i : m.I) :
    (m.tape i).run (m.code z)=.seq number (z.2 i) :=
  pos_eval (f:=fun j => D.seq number (z.2 j)) i rfl

theorem peek_eval (z : m.Config) : m.peek.run (m.code z) = m.observe (m.view z) := by
  rw [peek,run_both,observe]
  apply congrArg (D.pair (number z.1))
  apply array_eval
  intro i
  simp only [run_left,tape_eval,view]
  cases z.2 i <;> rfl

def act (i : m.I) : Edit m.Γ → Prog
  | .keep => m.tape i
  | .pop => (m.tape i).right
  | .push a => both (lit (number a)) (m.tape i)

theorem act_eval (z : m.Config) (i : m.I) (a : Edit m.Γ) :
    (m.act i a).run (m.code z)=.seq number (a.run (z.2 i)) := by
  cases a with
  | keep => exact m.tape_eval z i
  | pop => rw [act,run_right,tape_eval]; cases z.2 i <;> rfl
  | push => rw [act,run_both,tape_eval]; rfl

def branch (v : m.View) :=
  match m.call v with
  | none => copy
  | some (q,a) => both (lit (number q))
      (array ((Finite.all m.I).map fun i => m.act i (a i)))

def move := table (Finite.all m.View) m.observe m.peek m.branch

theorem move_eval (z : m.Config) : m.move.run (m.code z)=m.code (m.advance z) := by
  rw [move,table_eval m.inject (Finite.mem _) (m.peek_eval z),branch,advance]
  cases m.call (m.view z) with
  | none => rfl
  | some a =>
    rw [run_both,code]
    exact congrArg (D.pair (number a.1)) (array_eval _ _ _ (fun i => m.act_eval z i _))

end Device
end
end ModalDL.Transducer
