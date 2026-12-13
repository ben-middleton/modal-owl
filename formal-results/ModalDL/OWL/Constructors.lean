import ModalDL.OWL.Builder

namespace ModalDL.OWL.Builder
open DL Time Time.Prog Time.Compiler
variable {s : Sig}

def disjunction (a b : Prog) := Build.neg (Build.andC (Build.neg a) (Build.neg b))
def universal (r c : Prog) := Build.neg (Build.someC r (Build.neg c))
def count (j n : Prog) (p : Prog → Prog) :=
  let hi := Build.neg (p (bin .add n (num 1)))
  tests j 0 (p n) (tests j 1 hi (Build.andC (p n) hi))

def range (k : Nat) (p : Prog) := bin .add (bin .mul (num 3) p) (num k)
def dataTest (p r : Prog) := Build.data (num 1) p r

def operation (tab arg : Prog) : Prog :=
  let code := arg.left.left
  let p := arg.left.right
  let a := reference tab arg.right.left
  let b := reference tab arg.right.right
  let z := num 0
  tests code 0 Build.top <|
  tests code 1 (named p) <|
  tests code 3 (join (map p (leaf 3 current))) <|
  tests code 4 (Build.neg a) <|
  tests code 5 (Build.andC a b) <|
  tests code 6 (Build.someC p a) <|
  tests code 7 (count p.left p.right.left (fun k => Build.ge k p.right.right a)) <|
  tests code 8 (leaf 8 p) <|
  tests code 10 (unary 10 z a) <|
  tests code 11 (unary 11 z a) <|
  tests code 12 (Build.neg Build.top) <|
  tests code 13 (Build.someC p.left (leaf 3 p.right)) <|
  tests code 14 (disjunction a b) <|
  tests code 15 (universal p a) <|
  tests code 16 (dataTest p.left (range 1 p.right)) <|
  tests code 17 (Build.neg (dataTest p.left (range 2 p.right))) <|
  tests code 18 (dataTest p.left (range 3 p.right)) <|
  count p.left p.right.left (fun k => Build.data k p.right.right.left p.right.right.right)

theorem operation_eval (t : Table s) (c : Concept s) :
    (operation copy.left current).run (.pair (.seq Code.concept t) (Code.concept c)) =
      Enc.expr (layer (ref t) c) := by
  cases c with
  | oneOf l =>
    exact join_eval (map_to (a:=Enc.person) (l:=l) rfl (fun _ _ => rfl))
  | card op k r a =>
    cases op <;>
      simp [operation,Code.concept,Enc.unary,count,Code.compare,Build.neg,Build.andC,
        Build.ge,D.node,D.tag,reference,even,Op.run,idx_map _ Code.concept_inj] <;> rfl
  | dataCard op _ _ _ => cases op <;> rfl
  | neg _ | both _ _ | either _ _ | some _ _ | only _ _ | possible _ | necessary _ =>
    simp [operation,Code.concept,Enc.unary,disjunction,universal,Build.neg,Build.andC,
      Build.someC,D.node,D.tag,reference,even,Op.run,idx_map _ Code.concept_inj] <;> rfl
  | _ => rfl

def define (tab : Prog) :=
  let root := reference tab.outer current
  let body := after (operation copy.left current) (both tab.outer current)
  bind tab (array [both root body,both body root])

theorem define_eval {x} {tab : Prog} {t : Table s}
    (ht : tab.run x = D.seq Code.concept t) :
    (define tab).run x = D.seq (Enc.pairOf Enc.expr) (definitions t) := by
  unfold define definitions
  refine bind_to ht ?_
  intro c _
  have a := reference_eval (arg:=current) (tab:=tab.outer) (x:=.pair x (Code.concept c))
    (by rw [run_outer,ht]) (c:=c) rfl
  simp only [run_array_cons,run_array_nil,run_both,run_after,a,run_outer,ht,run_current,operation_eval]
  rfl

end ModalDL.OWL.Builder
