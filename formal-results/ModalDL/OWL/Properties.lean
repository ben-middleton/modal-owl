import ModalDL.OWL.Constructors

namespace ModalDL.OWL.Builder
open DL Time Time.Prog Time.Compiler
variable {s : Sig}

def typeOf (a : Prog) := a.left.left
def args (a : Prog) := a.left.right
def inv (a : Prog) := tests a.left 0 (tag 1 a.right) (tests a.left 1 (tag 0 a.right) a)

theorem inv_eval {x} {p : Prog} {r : Role s} (e : p.run x = Enc.role r) :
    (inv p).run x = Enc.role r.inv := by
  cases r <;> simp [inv,e,Enc.role,D.tag] <;> rfl

def incl (w t : Prog) := tag 0 (both w t)
def roleEq (r u : Prog) := array [incl (array [r]) u,incl (array [u]) r]
def sub (p q : Prog) := tag 0 (both p q)
def exclude (r u : Prog) := tag 1 (both r u)

def roles :=
  let k := typeOf copy
  let p := args copy
  tests k 4 (array [tag 0 p]) <|
  tests k 5 (bind (pairList p) (roleEq current.left current.right)) <|
  tests k 6 (map (pairList p) (tag 1 current)) <|
  tests k 7 (roleEq p.left (inv p.right)) <|
  tests k 12 (array [incl (num 0) p]) <|
  tests k 14 (array [incl (array [p]) (inv p)]) <|
  tests k 15 (array [exclude p (inv p)]) <|
  tests k 16 (array [incl (array [p,p]) p]) <|
  num 0

theorem roles_eval (l : Law s) : roles.run (Code.law l) = D.seq Enc.roleLaw l.roles := by
  cases l <;> simp [roles,typeOf,Code.law,Code.payload,D.tag,Law.roles]
  case sameRoles rs =>
    refine bind_to (a:=Enc.pairOf Enc.role) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  case disjointRoles rs =>
    refine map_to (a:=Enc.pairOf Enc.role) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  case inverse _ r => cases r <;> rfl
  case symmetric r => cases r <;> rfl
  case asymmetric r => cases r <;> rfl
  all_goals rfl

def datas :=
  let k := typeOf copy
  let p := args copy
  tests k 17 (array [tag 0 p]) <|
  tests k 18 (bind (pairList p) (array [tag 0 current,sub current.right current.left])) <|
  tests k 19 (map (pairList p) (tag 1 current)) <|
  tests k 21 (array [tag 2 (both p.left (range 1 p.right))]) <|
  num 0

theorem datas_eval (l : Law s) : datas.run (Code.law l) = D.seq Enc.dataLaw l.datas := by
  cases l <;> simp [datas,typeOf,Code.law,Code.payload,D.tag,Law.datas]
  case sameData ps =>
    refine bind_to (a:=Enc.pairOf Enc.prop) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  case disjointData ps =>
    refine map_to (a:=Enc.pairOf Enc.prop) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  all_goals rfl

def one := reference copy.left current.right.left
def two := reference copy.left current.right.right.left

def keys := tests (typeOf current) 23 (array [both one (args current)]) (num 0)

theorem keys_eval (t : Table s) (l : Law s) :
    keys.run (.pair (.seq Code.concept t) (Code.law l)) = D.seq (Enc.key Enc.expr) (l.keys t) := by
  cases l with
  | key k =>
    exact pair_congr (pair_congr (reference_eval rfl rfl) rfl) rfl
  | _ => rfl

def sign (b a : Prog) := tests b 1 a (Build.neg a)
def here :=
  let p := args current
  let k := typeOf current
  let q := p.right.right
  let fact := tests k 1 (Build.someC q.left (leaf 3 q.right)) (dataTest q.left (range 3 q.right))
  tests k 0 (Build.andC (leaf 3 p) one)
    (Build.andC (leaf 3 p.right.left) (sign p.left fact))

theorem here_eval (t : Table s) (a : Fact s) :
    here.run (.pair (.seq Code.concept t) (Code.fact a)) = Enc.expr (a.actual t) := by
  cases a with
  | member x c =>
    have h : one.run (.pair (.seq Code.concept t) (Code.fact (.member x c))) = Enc.expr (ref t c) :=
      reference_eval rfl rfl
    exact pair_congr rfl (pair_congr rfl h)
  | edge b _ _ _ | datum b _ _ _ => cases b <;> rfl

end ModalDL.OWL.Builder
