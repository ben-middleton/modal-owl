import ModalDL.Time.Bank

namespace ModalDL.Time.Compiler
open DL Roles Prog
variable {s : Sig} {m : Nat}

def extraList :=
  append (append (append (array [tag 0]) (map people (tag 1 current)))
    (map columns (tag 2 current))) (map slots (tag 3 current))

theorem extra_eval (t : Flat s m) :
    extraList.run (Enc.flat t) = D.seq Enc.extra (extras s m) :=
  app_eval (app_eval (app_eval rfl (map_to (people_eval t) (fun _ _ => rfl)))
    (map_to (columns_eval t) (fun _ _ => rfl))) (map_to (slots_eval t) (fun _ _ => rfl))

def extraMachines (v : Bool) :=
  map extraList (singleton (tag 1 (both current (lit (switch v)))))

theorem extraMachines_eval (t : Flat s m) (b : Bank (Role s)) (v : Bool) :
    (extraMachines v).run (Enc.flat t) =
    D.seq (fun a => Enc.automaton Enc.orient ((b.lift (m:=m)).machine a) (b.lift.name a))
      ((extras s m).map (fun e => .aux e v)) :=
  map_to (extra_eval t) (fun _ _ => rfl)

def otherMachines :=
  both (singleton (tag 2)) (append (extraMachines false) (extraMachines true))

def bankProg :=
  append (map copy.right expandMachine) (after otherMachines copy.left)

theorem bank_eval (t : Flat s m) (b : Bank (Role s)) :
    bankProg.run (.pair (Enc.flat t) (Enc.oldBank b)) =
      Enc.newBank (b.lift (m:=m)) := by
  unfold bankProg Enc.newBank Enc.bank alphabet
  refine app_eval (map_to (a:=fun a => Enc.automaton Enc.role (b.machine a) (b.name a)) rfl ?_) ?_
  · exact fun a _ => machine_eval (b.machine a) (b.name a) _
  · rw [run_after,run_left,run_copy,D.fst,otherMachines,run_both,D.seq]
    exact pair_congr rfl (app_eval (extraMachines_eval t b false) (extraMachines_eval t b true))

def prepared := after (both (after pack copy.left) bankProg)
  (both (after compilation copy.left) copy.right)

theorem prepared_eval (t : Input s) (b : Bank (Role s)) :
    prepared.run (.pair (Enc.input t) (Enc.oldBank b)) =
      .pair (Enc.theory (Target.reduce t)) (Enc.newBank (b.lift (m:=(table t).length))) := by
  simp only [prepared,run_after,run_left,run_right,run_copy,run_both,D.fst,D.snd,compile_eval,
    bank_eval,pack_eval]
  rfl

end ModalDL.Time.Compiler
