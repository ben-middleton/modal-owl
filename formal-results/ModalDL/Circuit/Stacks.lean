import ModalDL.Circuit.Control
import ModalDL.Time.Wire

/-! A delimited bit string can be manipulated without disturbing any
data below it. Each auxiliary stack may contain pending work. -/
namespace ModalDL.Circuit
open Stack Controller Time

def bits (x : Word) (a : Tape) := x.map some ++ a
def pack (x : Word) (a : Tape) := bits x (none::a)

@[simp] theorem bits_nil (a) : bits [] a=a := rfl
@[simp] theorem bits_cons (b x a) : bits (b::x) a=some b::bits x a := rfl
@[simp] theorem bits_append (x y a) : bits (x++y) a=bits x (bits y a) := by
  simp [bits]
@[simp] theorem pack_nil (a) : pack [] a=none::a := rfl
@[simp] theorem pack_cons (b x a) : pack (b::x) a=some b::pack x a := rfl
theorem pack_append (x y a) : pack (x++y) a=bits x (pack y a) := bits_append ..
@[simp] theorem pack_length (x a) : (pack x a).length=x.length+(a.length+1) := by
  simp [pack,bits]

def hasBit (h : Option Sym) := h.getD none |>.isSome
def active (h : Heads) := hasBit h.1
def saved (h : Heads) := hasBit h.2.1
def spare (h : Heads) := hasBit h.2.2
def top (h : Heads) := h.1.join.getD false

def change (x y z : Edit Sym) := atomic (fun _ => (x,y,z))
def pop := change .pop .keep .keep
def push (b : Sym) := change (.push b) .keep .keep
def hold := change .keep (.push none) .keep
def holdBoth := change .keep (.push none) (.push none)
def unhold := change .keep .pop .keep
def free := change .keep .keep .pop

theorem change_run (x y z : Edit Sym) (a b c) :
    (change x y z).Run (a,b,c) 1 (x.run a,y.run b,z.run c) :=
  act _ _

theorem push_run (b : Sym) (s : Tapes) :
    (push b).Run s 1 (b::s.1,s.2) := change_run ..
theorem pop_run (x : Sym) (a b c) :
    pop.Run (x::a,b,c) 1 (a,b,c) := change_run ..

def drop := seq (loop active pop) pop
def saveStep := atomic (fun h => (.pop,.push (h.1.getD none),.keep))
def dupStep := atomic (fun h => (.pop,.push (h.1.getD none),.push (h.1.getD none)))
def backStep := atomic (fun h => (.push (h.2.1.getD none),.pop,.keep))
def moreStep := atomic (fun h => (.push (h.2.2.getD none),.keep,.pop))

def save := seq hold (seq (loop active saveStep) pop)
def back := seq (loop saved backStep) unhold
def more := seq (loop spare moreStep) free
def dup := seq holdBoth (seq (loop active dupStep) (seq back (seq (push none) more)))

theorem drop_run (x a b c) : drop.Run (pack x a,b,c) (2*x.length+2) (a,b,c) := by
  have l : (loop active pop).Run (pack x a,b,c) (2*x.length+1) (none::a,b,c) := by
    induction x with
    | nil => exact stop _ rfl
    | cons i x ih =>
      rw [pack_cons, List.length_cons,show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
      exact again rfl (pop_run ..) ih
  exact l.thenDo (pop_run ..)

theorem move (x a b c) : (loop active saveStep).Run (pack x a,b,c) (2*x.length+1)
    (none::a,bits x.reverse b,c) := by
  induction x generalizing b with
  | nil => exact stop _ rfl
  | cons i x ih =>
    simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons]
    rw [show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
    exact again rfl (act _ _) (ih (some i::b))

theorem save_run (x a b c) : save.Run (pack x a,b,c) (2*x.length+3) (a,pack x.reverse b,c) := by
  rw [show 2*x.length+3=1+(2*x.length+1+1) by omega]
  exact (change_run ..).thenDo ((move ..).thenDo (pop_run ..))

theorem back_run (x a b c) : back.Run (a,pack x b,c) (2*x.length+2) (bits x.reverse a,b,c) := by
  have l : (loop saved backStep).Run (a,pack x b,c) (2*x.length+1)
      (bits x.reverse a,none::b,c) := by
    induction x generalizing a with
    | nil => exact stop _ rfl
    | cons i x ih =>
      simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons]
      rw [show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
      exact again rfl (act _ _) (ih (some i::a))
  exact l.thenDo (change_run ..)

theorem more_run (x a b c) : more.Run (a,b,pack x c) (2*x.length+2) (bits x.reverse a,b,c) := by
  have l : (loop spare moreStep).Run (a,b,pack x c) (2*x.length+1)
      (bits x.reverse a,b,none::c) := by
    induction x generalizing a with
    | nil => exact stop _ rfl
    | cons i x ih =>
      simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons]
      rw [show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
      exact again rfl (act _ _) (ih (some i::a))
  exact l.thenDo (change_run ..)

end ModalDL.Circuit
