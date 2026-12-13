import ModalDL.Verifier.Lists
import ModalDL.Automaton.Alphabet

/-! Extract the occurring terms and the contribution of each binary
bound. A structural sweep visits each input subtree once. -/
namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate
variable {A : Type} {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u : D} {p : Prog}

def input (t : Theory s m) (b : Bank (Node s m)) (u : D) :=
  D.pair u (.pair (Enc.theory t) (Enc.newBank b))

def axioms (a : Prog) := a.right.left.right.right
def symbols (a : Prog) := after Regex.Emit.symbols a.right.left
def rules (a : Prog) := (after Regex.Emit.decoder a.right.left).right
def pickRoots :=
  let a := copy.right
  let func := array [unary 7 (both (num 2) a) (leaf 0)]
  tests copy.left 0 (array [a.left,a.right]) <|
  tests copy.left 1 (array [a]) (tests copy.left 4 func no)

def collectParts := both Compiler.tree (append Compiler.first Compiler.second)
def subtree := after (fold collectParts) (both no current)
def subs (a : Prog) := append (array [leaf 13,leaf 0,leaf 12])
  (bind (bind (axioms a) (after pickRoots current)) subtree)

def number :=
  let k := current.left.left
  let v := current.left.right
  tests k 7 v.left <| tests k 9 v.right.right <| tests k 6 yes (tests k 15 yes no)

def maxDegree (a : Prog) := bin .add yes (sumList (subs a) number)

theorem axioms_eval (h : p.run x = input t b u) : (axioms p).run x = .seq Enc.ax t :=
  snd (snd (fst (snd h)))

theorem symbols_eval (h : p.run x = input t b u) :
    (symbols p).run x = .seq Enc.orient (alphabet s m) := by
  rw [symbols,run_after,fst (snd h),Regex.Emit.symbols_eval]

theorem rules_eval (h : p.run x = input t b u) :
    (rules p).run x = .seq (Regex.Emit.rule Enc.orient) (Regex.grammar t).rules := by
  rw [rules,run_right,run_after,fst (snd h),Regex.Emit.decoder_eval]; rfl

theorem pickRoots_eval (a : Ax s m) : pickRoots.run (Enc.ax a)=.seq Enc.concept (roots a) :=
  by cases a <;> rfl

theorem collect_node (h l r : D) (f : A → D) (ls rs)
    (a : sweep collectParts.run (.num 0) l = .seq f ls)
    (b : sweep collectParts.run (.num 0) r = .seq f rs) :
    sweep collectParts.run (.num 0) (.node h l r) = .pair (.node h l r) (.seq f (ls++rs)) := by
  apply sweep_node _ _ _ _ _ _ _ _ a b
  · exact Compiler.pair_congr rfl (app_eval rfl rfl)
  have := D.seq_append f ls rs
  simp only [budget,D.mass]; omega

theorem parts_eval (c : C s m) :
    sweep collectParts.run (.num 0) (Enc.concept c) = .seq Enc.concept (parts c) := by
  have z : sweep collectParts.run (.num 0) (.num 0)=.seq (@Enc.concept s m) [] := rfl
  induction c with
  | both c d a b | either c d a b =>
    simp only [Enc.concept]; exact collect_node _ _ _ _ _ _ a b
  | neg _ a | some _ _ a | only _ _ a | ge _ _ _ a =>
    simp only [Enc.concept,Enc.unary]
    rw [collect_node _ _ _ _ _ _ a z,List.append_nil]; rfl
  | _ =>
    simp only [Enc.concept,Enc.leaf]
    exact collect_node _ _ _ _ _ _ z z

theorem subs_eval (h : p.run x=input t b u) : (subs p).run x=.seq Enc.concept (terms t) :=
  app_eval rfl (bind_to (bind_to (a:=Enc.ax) (b:=Enc.concept) (axioms_eval h)
    (fun a _ => pickRoots_eval a)) (fun c _ => parts_eval c))

theorem number_eval (c : C s m) (x) : number.run (.pair x (Enc.concept c))=.num (bill c) :=
  by cases c <;> rfl

theorem maxDegree_eval (h : p.run x=input t b u) : (maxDegree p).run x=.num (degree t) := by
  rw [maxDegree,run_bin,len_sum (subs_eval h) (g:=bill) (fun c _ => number_eval c _)]
  rfl

end ModalDL.Verifier
