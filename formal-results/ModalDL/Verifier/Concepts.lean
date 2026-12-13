import ModalDL.Verifier.Edges

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance Regex.Emit
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u : D} {p r c z v q : Prog} {a : Target.Op s m} {f : C s m} {w : Local}

def hits (z r c v : Prog) := count (rowOf z)
  (bothTrue (has current.right.left (normalize (outer r))) (same (trueAt current.left (outer c)) (outer v)))

theorem hits_eval {d : Bool} (k : z.run x=Code.star id w) (e : r.run x=Enc.op a)
    (j : c.run x=Enc.concept f) (g : v.run x=switch d) :
    (hits z r c v).run x=.num (takeCount (row w) (query a f d)) := by
  apply counted (row_eval k)
  intro i _
  exact (has_eval (l:=i.edge) rfl (norm_eval (out e))).and
    ((trueAt_eval (y:=i.dest) rfl (out j)).iff (isTrue (out g)))

def tagOf := current.left.left
def arg := current.left.right
def leftArg := current.right.left
def rightArg := current.right.right

def concept (p z : Prog) :=
  let src := (outer z).left
  let h := trueAt src current
  let x := trueAt src leftArg
  let y := trueAt src rightArg
  let start := beginAt (outer p) src (normalize arg) leftArg
  let pick := hits (outer z) arg leftArg
  Prog.tests tagOf 0 h <|
  Prog.tests tagOf 12 (negate h) <|
  Prog.tests tagOf 4 (same h (negate x)) <|
  Prog.tests tagOf 5 (same h (bothTrue x y)) <|
  Prog.tests tagOf 14 (same h (eitherTrue x y)) <|
  Prog.tests tagOf 8 (same h (has (reflexive src) (normalize arg))) <|
  Prog.tests tagOf 7 (same h (leq arg.left (hits (outer z) arg.right leftArg yes))) <|
  Prog.tests tagOf 6 (bothTrue (implies h (leq yes (pick yes)))
    (implies (negate h) (start no))) <|
  Prog.tests tagOf 15 (bothTrue (implies (negate h) (leq yes (pick no)))
    (implies h (start yes))) yes

set_option maxHeartbeats 600000 in
theorem concept_eval (h : p.run x=input t b u) (k : z.run x=Code.star id w) (f : C s m) :
    Yes (concept p z) (.pair x (Enc.concept f)) (evaluate b w f) := by
  have g (c : C s m) : Yes (trueAt (outer z).left current) (.pair x (Enc.concept c))
      (holds w.src c) := trueAt_eval (source (out k)) rfl
  cases f <;>
    simp only [concept,decideAt,tagOf,run_left,run_current,Enc.concept,Enc.unary,Enc.leaf,D.node,
      D.tag,D.fst,D.num.injEq,Nat.reduceEqDiff,↓reduceIte,evaluate,trivial_yes]
  case top => exact g .top
  case bot => exact (g .bot).not
  case neg a => exact (g (.neg a)).iff (trueAt_eval (source (out k)) rfl).not
  case both a c =>
    exact (g (.both a c)).iff ((trueAt_eval (source (out k)) rfl).and (trueAt_eval (source (out k)) rfl))
  case either a c =>
    exact (g (.either a c)).iff ((trueAt_eval (source (out k)) rfl).or (trueAt_eval (source (out k)) rfl))
  case self r =>
    exact (g (.self r)).iff (has_eval (l:=loopAt w.src) (refl_eval (source (out k))) (norm_eval (a:=r) rfl))
  case ge n r c =>
    apply (g (.ge n r c)).iff
    exact le rfl (hits_eval (d:=true) (out k) rfl rfl rfl)
  case some r c =>
    apply Yes.and
    · apply (g (.some r c)).imp
      exact le rfl (hits_eval (d:=true) (out k) rfl rfl rfl)
    · apply (g (.some r c)).not.imp
      exact begin_eval (out h) (source (out k)) (norm_eval (a:=r) rfl) rfl rfl
  case only r c =>
    apply Yes.and
    · apply (g (.only r c)).not.imp
      exact le rfl (hits_eval (d:=false) (out k) rfl rfl rfl)
    · apply (g (.only r c)).imp
      exact begin_eval (out h) (source (out k)) (norm_eval (a:=r) rfl) rfl rfl

def checkAx (z : Prog) :=
  let src := (outer z).left
  Prog.tests current.left 0 (implies (trueAt src current.right.left) (trueAt src current.right.right)) <|
  Prog.tests current.left 4 (negate (trueAt src (unary 7 (both (num 2) current.right) (leaf 0)))) yes

theorem checkAx_eval (k : z.run x=Code.star id w) (a : Ax s m) :
    Yes (checkAx z) (.pair x (Enc.ax a)) (Certificate.checkAx w.src a) := by
  cases a <;> simp only [checkAx,decideAt,run_left,run_current,Enc.ax,D.tag,D.fst,D.num.injEq,
    Nat.reduceEqDiff,↓reduceIte,Certificate.checkAx,trivial_yes]
  · exact (trueAt_eval (source (out k)) rfl).imp (trueAt_eval (source (out k)) rfl)
  · exact (trueAt_eval (source (out k)) rfl).not

end ModalDL.Verifier
