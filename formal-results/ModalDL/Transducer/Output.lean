import ModalDL.Transducer.Scan

namespace ModalDL.Transducer
open Time Prog Circuit

def executeStep :=
  let s := copy.right
  let a := bin .mul (num 2) s.left
  tests copy.left 0 (both (num 0) s)
    (tests copy.left 3 (both (both s.left s.right.left) s.right.right)
      (both (bin .add a (tests copy.left 1 (num 0) (num 1))) s.right))

theorem execute_step (s : D) (a : Action) :
    executeStep.run (.pair (token a) s)=execute s a := by
  rcases a with _|⟨_|_⟩|_ <;>
    simp [executeStep,token,execute,Action.apply,Op.run,val]

theorem size_split (s : D) : s.left.mass+s.right.mass≤s.mass+1 := by
  cases s with
  | num => simp [D.left,D.right,D.mass]
  | pair => simp only [D.fst,D.snd,D.mass]; omega

theorem execute_space (s : D) (a : Action) :
    (execute s a).mass ≤ s.mass+10 := by
  have l := size_split s
  have h := size_split s.right
  cases a with
  | zero => rw [execute,Action.apply,D.mass,D.zero]; omega
  | combine => rw [execute,Action.apply,D.mass,D.mass]; omega
  | digit b =>
    have := D.log_sum (2*s.left.nat) (val b)
    have := D.log_product 2 s.left.nat
    have := Nat.log2_le_self 2
    have := Nat.log2_le_self (val b)
    have : val b≤1 := by cases b <;> decide
    have := s.left.nat_le
    rw [execute,Action.apply,D.mass,D.mass]; omega

def decode (p : Prog) := (scan (parse p) (num 0) (pad (parse p)) executeStep).left

theorem decode_eval {x y : D} {p} (h : Prog.run p x=.seq switch y.word) :
    (decode p).run x = y := by
  have g := small_scan (g:=id) (op:=execute) (seed:=D.num 0) execute_step
    (by simp) execute_space (parse_eval h)
  rw [decode,run_left]
  change ((scan (parse p) (lit (id (D.num 0))) _ _).run x).left = y
  rw [g,execution]; rfl

end ModalDL.Transducer
