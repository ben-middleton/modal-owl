import ModalDL.Time.Flatten

namespace ModalDL.Time.Compiler
open DL Prog
variable {s : Sig} {X : Type}

theorem pair_congr {a b c d : D} (h : a = b) (g : c = d) : D.pair a c = D.pair b d :=
  by rw [h,g]

/-- Each selector takes the program producing a task as its argument. -/
def rs (p : Prog) := p.left
def ds (p : Prog) := p.right.left
def subs (p : Prog) := p.right.right.left
def keys (p : Prog) := p.right.right.right.left
def here (p : Prog) := p.right.right.right.right.left
def there (p : Prog) := p.right.right.right.right.right
def assemble (r d a k h t : Prog) := both r (both d (both a (both k (both h t))))

def flatTask :=
  let a := copy.left
  let use := replaceAt current.outer
  assemble (rs a) (ds a)
    (map (subs a) (both (use current.left) (use current.right)))
    (map (keys a) (both (use current.left) current.right))
    (map (here a) (use current))
    (map (there a) (use current))

theorem flat_eval (t : Input s) (tab : List (Expr s)) :
    flatTask.run (.pair (Enc.task Enc.expr t) (.seq Enc.expr tab)) =
      Enc.task Enc.plain (t.map (flat tab)) := by
  simp only [flatTask,assemble,run_both,rs,ds,subs,keys,here,there,run_left,run_right,
    run_copy,D.fst,D.snd,Enc.task,DL.Task.map,D.pair.injEq,true_and]
  refine ⟨map_to (a:=Enc.pairOf Enc.expr) rfl ?_,map_to (a:=Enc.key Enc.expr) rfl ?_,
    map_to (a:=Enc.expr) rfl ?_,map_to (a:=Enc.expr) rfl ?_⟩
  · intro p _
    rw [run_both,Enc.pairOf]
    exact pair_congr (replace_eval rfl rfl) (replace_eval rfl rfl)
  · intro k _
    rw [run_both,Enc.key]
    exact pair_congr (replace_eval rfl rfl) rfl
  · exact fun _ _ => replace_eval rfl rfl
  · exact fun _ _ => replace_eval rfl rfl

theorem enumerate (l : List X) : (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem <;> simp

def compilation :=
  let a := both copy.left.right current
  save (after tableProg copy.right)
    (both copy.left.left (both (after flatTask a) (map current (replaceAt current.outer current))))

theorem compile_eval (t : Input s) : compilation.run (Enc.input t) = Enc.flat (compile t) := by
  have list : D.seq (fun i => Enc.plain ((compile t).body i)) (List.finRange (table t).length) =
      .seq (fun c => Enc.plain (flat (table t) c)) (table t) := by
    have h := D.seq_map (fun c => Enc.plain (flat (table t) c)) (table t).get
      (List.finRange (table t).length)
    rw [enumerate] at h
    exact h.symm
  simp only [compilation,run_save,run_after,run_both,run_copy,run_left,run_right,
    Enc.input,D.snd,D.fst,run_current,table_eval,flat_eval,Enc.flat,list]
  refine congrArg (D.pair _) (congrArg (D.pair _)
    (map_eval _ _ _ Enc.expr (table t) _ rfl ?_))
  intro a _
  exact replace_eval rfl rfl

end ModalDL.Time.Compiler
