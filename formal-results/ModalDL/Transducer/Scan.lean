import ModalDL.Transducer.Decode

namespace ModalDL.Transducer
open Time Prog Circuit
variable {A B : Type} {f : A → D} {g : B → D} {op : B → A → B}

def double (p : Prog) := both p p
def pad (p : Prog) := double (double (double (double p)))

theorem small_scan {step : Prog} {seed : B}
    (run : ∀ s i, step.run (.pair (f i) (g s))=g (op s i))
    (small : (g seed).mass≤10)
    (grow : ∀ s i, (g (op s i)).mass ≤ (g s).mass+10)
    {x : D} {p : Prog} {l} (h : p.run x=.seq f l) :
    (scan p (lit (g seed)) (pad p) step).run x = g (l.foldl op seed) := by
  have sum (xs : List A) (a) : (g (xs.foldl op a)).mass ≤ (g a).mass+10*xs.length := by
    induction xs generalizing a with
    | nil => simp
    | cons i xs ih =>
      have := ih (op a i)
      have := grow a i
      rw [List.foldl_cons,List.length_cons]; omega
  apply scan_eval (enc:=g) (a:=seed) (seed:=lit (g seed)) h rfl run
  intro ys zs k
  have u := D.seq_append f ys zs
  have := D.seq_length f ys
  have := sum ys seed
  have := (D.seq f zs).pos
  simp only [pad,double,run_both,h,k,D.mass]
  omega

def token : Action → D
  | .zero => .num 0
  | .digit false => .num 1
  | .digit true => .num 2
  | .combine => .num 3

def flag : Option Bool → D
  | none => .num 0
  | some false => .num 1
  | some true => .num 2

def pack (r : Reader) := D.pair (flag r.1) (D.seq token r.2)

def parseStep :=
  let z := copy.right.right
  tests copy.right.left 0
    (tests copy.left 1 (both (num 0) (both (num 3) z)) (both (num 1) z))
    (tests copy.right.left 1
      (tests copy.left 1 (both (num 2) z) (both (num 0) (both (num 0) z)))
      (both (num 1) (both (tests copy.left 1 (num 2) (num 1)) z)))

theorem parse_step (s : Reader) (b : Bool) :
    parseStep.run (.pair (switch b) (pack s)) = pack (read s b) := by
  rcases s with ⟨_|⟨_|_⟩,l⟩ <;> cases b <;>
    simp [parseStep,read,pack,flag,D.seq,token,switch]

theorem parse_space (s : Reader) (b : Bool) :
    (pack (read s b)).mass ≤ (pack s).mass+10 := by
  have l := Nat.log2_le_self 3
  have l := Nat.log2_le_self 2
  have l := Nat.log2_le_self 1
  rcases s with ⟨_|⟨_|_⟩,l⟩ <;> cases b <;>
    simp only [read,pack,flag,D.seq,token,D.mass,Nat.log2_zero] <;> omega

def parse (p : Prog) :=
  (scan p (lit (pack (none,[]))) (pad p) parseStep).right

theorem parse_eval {x y : D} {p} (h : Prog.run p x=.seq switch y.word) :
    (parse p).run x = D.seq token (commands y) := by
  have g := small_scan (seed:=(none,[])) parse_step
    (by simp [pack,flag,D.seq,D.mass]) parse_space h
  rw [parse,run_right,g,read_word,List.append_nil]; rfl

end ModalDL.Transducer
