import ModalDL.Time.Encode

namespace ModalDL.Time.Compiler
open DL Prog
variable {s : Sig} {X : Type}

def tree := copy.left.right
def opcode := tree.left.left
def payload := tree.left.right
def env := copy.left.left
def first := copy.right.left
def second := copy.right.right

def collect : Prog :=
  let tail := append first second
  let arg := tree.right.left
  tests opcode 10 (both arg tail)
    (tests opcode 11 (both (unary 4 (num 0) arg) tail) tail)

def addBody (k : Nat) (x z : D) : D :=
  if k = 10 then .pair x z else if k = 11 then .pair (Enc.unary 4 (.num 0) x) z else z

theorem collect_at (k : Nat) (p x y : D) (a : X → D) (l r) :
    collect.run (frame (.num 0) (.node (.tag k p) x y) (.seq a l) (.seq a r)) =
      addBody k x (.seq a (l++r)) := by
  simp [collect,tree,opcode,first,second,frame,D.node,D.tag,Enc.unary,
    addBody,append,Op.run,← List.map_append,D.seq_id]

theorem collect_node (k : Nat) (p x y : D) (a : X → D) (l r)
    (u : sweep collect.run (.num 0) x = .seq a l)
    (v : sweep collect.run (.num 0) y = .seq a r) :
    sweep collect.run (.num 0) (.node (.tag k p) x y) =
      addBody k x (.seq a (l++r)) := by
  apply sweep_node _ _ _ _ _ _ _ _ u v (collect_at k p x y a l r)
  have g := D.seq_append a l r
  have := Nat.log2_le_self 4
  unfold addBody
  split
  · simp only [D.mass,budget,D.node,D.tag]; omega
  · split <;> simp only [budget,Enc.unary,D.node,D.tag,D.mass] <;> omega

theorem collect_eval (c : Expr s) :
    sweep collect.run (.num 0) (Enc.expr c) = .seq Enc.expr (bodies c) := by
  have z : sweep collect.run (.num 0) (.num 0) = .seq (@Enc.expr s) [] := rfl
  induction c with
  | label a => exact nomatch a
  | modal k c ih =>
    unfold Enc.expr at ih
    cases k <;> simp only [Enc.expr,Enc.term,Enc.unary] <;>
      rw [collect_node _ _ _ _ Enc.expr _ _ ih z,List.append_nil] <;> rfl
  | conj a b ih jh => exact collect_node 5 _ _ _ Enc.expr _ _ ih jh
  | neg c ih | ex _ c ih | ge _ _ c ih =>
    unfold Enc.expr at ih
    simp only [Enc.expr,Enc.term,Enc.unary]
    rw [collect_node _ _ _ _ Enc.expr _ _ ih z,List.append_nil]
    rfl
  | _ =>
    simp only [Enc.expr,Enc.term,Enc.leaf]
    rw [collect_node _ _ _ _ Enc.expr _ _ z z]
    rfl

theorem unique_map (f : X → D) [DecidableEq X] (inj : ∀ a b, f a = f b ↔ a = b)
    (xs : List X) : distinct (xs.map f) = (distinct xs).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have m : f a ∈ xs.map f ↔ a ∈ xs := by simp [inj]
    simp only [List.map_cons,distinct,m,ih]
    split <;> rfl

theorem idx_map (f : X → D) [DecidableEq X] (inj : ∀ a b, f a = f b ↔ a = b)
    (xs : List X) (a : X) : (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.idxOf_cons,cond_eq_if,inj,ih]

def rootTerms : Prog :=
  let pairs := copy.right.right.left
  let keys := copy.right.right.right.left
  let here := copy.right.right.right.right.left
  let there := copy.right.right.right.right.right
  append (append (append here there) (append (map pairs current.left) (map pairs current.right)))
    (map keys current.left)

theorem rootTerms_eval (t : Input s) : rootTerms.run (Enc.task Enc.expr t) =
    .seq Enc.expr t.roots := by
  unfold rootTerms Task.roots
  refine app_eval (app_eval (app_eval rfl rfl) (app_eval ?_ ?_)) ?_
  · exact map_to (a:=Enc.pairOf Enc.expr) rfl (fun _ _ => rfl)
  · exact map_to (a:=Enc.pairOf Enc.expr) rfl (fun _ _ => rfl)
  · exact map_to (a:=Enc.key Enc.expr) rfl (fun _ _ => rfl)

def tableProg := op .unique (bind rootTerms (after (fold collect) (both (num 0) current)))

theorem table_eval (t : Input s) : tableProg.run (Enc.task Enc.expr t) = .seq Enc.expr (table t) := by
  have b : (bind rootTerms (after (fold collect) (both (num 0) current))).run
      (Enc.task Enc.expr t) = .seq Enc.expr (t.roots.flatMap bodies) :=
    bind_to (rootTerms_eval t) (fun c _ => collect_eval c)
  rw [tableProg,run_op,b,Op.run,D.list_seq,unique_map _ Enc.expr_inj,D.seq_id]
  rfl

end ModalDL.Time.Compiler
