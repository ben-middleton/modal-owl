import ModalDL.OWL.Properties

namespace ModalDL.OWL.Builder
open DL Time Time.Prog Time.Compiler
variable {s : Sig}

def equivalent (c e : Prog) := array [both c e,both e c]
def part (tab xs : Prog) :=
  map (pairList xs) (both (reference tab.outer current.left)
    (Build.neg (reference tab.outer current.right)))

def func (r : Prog) := both Build.top (Build.neg (Build.ge (num 2) r Build.top))

def inclusions :=
  let k := typeOf current
  let p := args current
  let r := current.right
  let a := reference copy.left.outer
  let joined := join (map r (a current))
  let x := leaf 3 (tag 0 current.left)
  let y := leaf 3 (tag 0 current.right)
  tests k 0 (array [both one two]) <|
  tests k 1 (bind (pairList r) (equivalent (a current.left) (a current.right))) <|
  tests k 2 (part copy.left r) <|
  tests k 3 (append (equivalent (named p) joined) (part copy.left r)) <|
  tests k 8 (array [both (Build.someC p Build.top) one]) <|
  tests k 9 (array [both Build.top (universal p one)]) <|
  tests k 10 (array [func p]) <|
  tests k 11 (array [func (inv p)]) <|
  tests k 13 (array [both Build.top (Build.neg (leaf 8 p))]) <|
  tests k 20 (array [both (dataTest p (num 0)) one]) <|
  tests k 22 (array [both Build.top (Build.neg (Build.data (num 2) p (num 0)))]) <|
  tests k 24 (map (pairList p) (both x y)) <|
  tests k 25 (map (pairList p) (both x (Build.neg y))) <|
  num 0

theorem equivalent_eval {c e : Expr s} {x} {u v : Prog}
    (h : u.run x = Enc.expr c) (g : v.run x = Enc.expr e) :
    (equivalent u v).run x = D.seq (Enc.pairOf Enc.expr) (Law.eqv c e) :=
  pair_congr (pair_congr h g) (pair_congr (pair_congr g h) rfl)

theorem neg_eval {c : Expr s} {x} {u : Prog} (h : u.run x = Enc.expr c) :
    (Build.neg u).run x = Enc.expr (.neg c) := pair_congr rfl (pair_congr h rfl)

theorem part_eval {x} {xs tab : Prog} {t : Table s} {cs}
    (ht : tab.run x = .seq Code.concept t) (hx : xs.run x = .seq Code.concept cs) :
    (part tab xs).run x = D.seq (Enc.pairOf Enc.expr) (Law.apart t cs) := by
  refine map_to (pairList_eval hx) ?_
  intro q _
  have a : tab.outer.run (.pair x (Enc.pairOf Code.concept q)) = D.seq Code.concept t := ht
  rw [run_both,Enc.pairOf]
  exact pair_congr (reference_eval a rfl) (neg_eval (reference_eval a rfl))

set_option maxHeartbeats 800000 in
theorem inclusions_eval (t : Table s) (l : Law s) :
    inclusions.run (.pair (.seq Code.concept t) (Code.law l)) =
      D.seq (Enc.pairOf Enc.expr) (l.inclusions t) := by
  cases l <;> simp [inclusions,typeOf,Code.law,Code.payload,D.tag,Law.inclusions]
  case sub c e =>
    exact pair_congr (pair_congr (reference_eval rfl rfl) (reference_eval rfl rfl)) rfl
  case equivalent cs =>
    refine bind_to (a:=Enc.pairOf Code.concept) (pairList_eval rfl) ?_
    intro z _
    exact equivalent_eval (reference_eval rfl rfl) (reference_eval rfl rfl)
  case disjoint cs => exact part_eval rfl rfl
  case disjointUnion i cs =>
    refine app_eval (equivalent_eval rfl ?_) (part_eval rfl rfl)
    exact join_eval (map_to (a:=Code.concept) rfl (fun c _ => reference_eval rfl rfl))
  case domain r c => exact pair_congr (pair_congr rfl (reference_eval rfl rfl)) rfl
  case range r c =>
    refine pair_congr (pair_congr rfl ?_) rfl
    unfold universal
    exact neg_eval (c:=.ex r (.neg (ref t c)))
      (pair_congr rfl (pair_congr (neg_eval (reference_eval rfl rfl)) rfl))
  case inverseFunctional r => cases r <;> rfl
  case dataDomain _ c => exact pair_congr (pair_congr rfl (reference_eval rfl rfl)) rfl
  case same as =>
    refine map_to (a:=Enc.pairOf Enc.fin) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  case different as =>
    refine map_to (a:=Enc.pairOf Enc.fin) ?_ (fun _ _ => rfl)
    exact pairList_eval rfl
  all_goals rfl

end ModalDL.OWL.Builder
