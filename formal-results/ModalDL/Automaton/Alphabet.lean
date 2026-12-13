import ModalDL.Automaton.Theory

namespace ModalDL.Regex.Emit
open DL Roles Target Time Prog Compiler
variable {s : Sig} {m : Nat}

/-- The compiler for the auxiliary role directory only reads the
signature and the number of slots. Supply the latter as a list. -/
def blank (s : Sig) (m : Nat) : Flat s m := ⟨{},fun _ => .top⟩

def shape :=
  let z := num 0
  both copy.left (both (assemble z z z z z z) (map copy.right.left (leaf 0)))

theorem shape_eval (t : Theory s m) :
    shape.run (Enc.theory t) = Enc.flat (blank s m) :=
  pair_congr rfl (pair_congr rfl (map_eval _ _ _ Enc.fin _ _ rfl (fun _ _ => rfl)))

def auxLetters (v : Bool) :=
  map (after extraList shape) (tag 1 (both current (lit (switch v))))

theorem aux_eval (t : Theory s m) (v : Bool) :
    (auxLetters v).run (Enc.theory t) =
      D.seq Enc.orient ((extras s m).map (fun e => Node.aux e v)) := by
  have h : (after extraList shape).run (Enc.theory t) = D.seq Enc.extra (extras s m) := by
    rw [run_after,shape_eval,extra_eval]
  exact map_to h (fun _ _ => rfl)

def symbols :=
  append (map (Compiler.originals copy.left.right.right.left) (tag 0 current))
    (both (tag 2) (append (auxLetters false) (auxLetters true)))

theorem symbols_eval (t : Theory s m) :
    symbols.run (Enc.theory t) = D.seq Enc.orient (Roles.alphabet s m) := by
  have h := originals_eval s (roles:=copy.left.right.right.left) (x:=Enc.theory t) rfl
  unfold symbols Roles.alphabet
  exact app_eval (map_to h (fun _ _ => rfl))
    (pair_congr rfl (app_eval (aux_eval t false) (aux_eval t true)))

def decoder := both symbols (bind copy.right.right (after prodRules current))

theorem decoder_eval (t : Theory s m) :
    decoder.run (Enc.theory t) = data (grammar t) Enc.orient :=
  pair_congr (symbols_eval t) (bind_to (a:=Enc.ax) rfl (fun r _ => productions_eval r))

end ModalDL.Regex.Emit
