import ModalDL.Circuit.Driver
import ModalDL.Automaton.Scan

/-! Getting back a tree from its prefix word is itself a polynomial
program. The first pass collects commands in reverse order. Hence
the second pass can build each number most significant digit first
and reach each pair only after building both of its children. -/
namespace ModalDL.Transducer
open Time Circuit

abbrev Reader := Option Bool × List Action

def read (s : Reader) (b : Bool) : Reader :=
  match s.1,b with
  | none,false => (some false,s.2)
  | none,true => (none,.combine::s.2)
  | some false,false => (none,.zero::s.2)
  | some false,true => (some true,s.2)
  | some true,x => (some false,.digit x::s.2)

def numeral (w : Word) := Action.zero::w.reverse.map Action.digit

def commands : D → List Action
  | .num n => numeral (D.digits n)
  | .pair a b => commands b ++ commands a ++ [.combine]

theorem read_wire (w : Word) (s : List Action) :
    (D.wire w).foldl read (some false,s) = (none,numeral w ++ s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    change (D.wire w).foldl read (some false,.digit b::s) = _
    rw [ih]
    simp [numeral]

theorem read_word (x : D) (s : List Action) :
    x.word.foldl read (none,s) = (none,commands x ++ s) := by
  induction x generalizing s with
  | num n => exact read_wire _ _
  | pair a b ih jh =>
    change (a.word++b.word).foldl read (none,.combine::s) = _
    rw [List.foldl_append,ih,jh]
    simp [commands]

def execute (s : D) (a : Action) := a.apply s
def value (w : Word) := w.foldr (fun b n => 2*n+val b) 0

theorem value_bin (n : Nat) : value (bin n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n=0
    · rw [e,bin_zero]; rfl
    rw [bin_cons e]
    change 2*value (bin (n/2))+val (low n) = n
    rw [ih _ (by omega),norm]; omega

theorem value_digits (n : Nat) : value (D.digits n) = n := by
  by_cases h : n=0
  · rw [h]
    simp [D.digits,value,val,show List.range 1=[0] from rfl]
  · simpa [bin,h] using value_bin n

theorem digits_exec (w : Word) (s : D) :
    (numeral w).foldl execute s = .pair (.num (value w)) s := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : numeral (b::w)=numeral w ++ [.digit b] := by simp [numeral]
    rw [e,List.foldl_append,ih]
    rfl

theorem execution (x s : D) : (commands x).foldl execute s=.pair x s := by
  induction x generalizing s with
  | num n => rw [commands,digits_exec,value_digits]
  | pair a b ih jh =>
    rw [commands,List.foldl_append,List.foldl_append,jh,ih]
    rfl

end ModalDL.Transducer
