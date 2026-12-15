import ModalEL.FP.Syntax
import ModalEL.FP.Rules

/-! Compile fixed tables and symbolic identifiers into the common
prefix code. A block unrolls a *fixed*, finite table into the syntax of a
stream. Only bounded loops and reads depend on the machine input. -/

namespace ModalEL.FP.Emit
open ModalDL ModalDL.Time ModalDL.Transducer Horn Simulation Log Full

variable {A : Type}

def item (d : D) := true :: d.word
def endList := (D.num 0).word

theorem seq_word (f : A → D) (xs : List A) :
    (D.seq f xs).word = (xs.flatMap fun a => item (f a)) ++ endList := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [D.seq, D.word, ih, List.flatMap_cons, List.append_assoc]
    rfl

def block (xs : List A) (f : A → Stream) : Stream :=
  xs.foldr (fun a tail => f a ++ tail) (.fixed [])

theorem run_block (x y r) (xs : List A) (f : A → Stream) :
    (block xs f).run x y r = xs.flatMap (fun i => (f i).run x y r) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, ← ih]; rfl

def name (i : Term) : Stream := .fixed [true] ++ Stream.number i
theorem run_name (x y r i) :
    (name i).run x y r = item (D.num (Term.eval x.length r i)) := rfl

/-- A pair marker followed by two subtrees, with a constant tag as the
left subtree when writing an OWL constructor. -/
def join (a b : Stream) := Stream.fixed [true] ++ a ++ b
private def tag (k : Nat) (b : Stream) := join (.fixed (D.num k).word) b
private def atom (i : Term) := tag 2 (.number i)

private def body : List Term → Stream
  | [] => .fixed (D.num 0).word
  | i :: xs => tag 4 (join (atom i) (body xs))

def rule (xs : List Term) (j : Term) :=
  Stream.fixed [true] ++ tag 0 (tag 0 (join (body xs) (atom j)))

def pack (r : Rule Nat) := Code.ax (.core (law r))

theorem run_join (x y r a b) :
    (join a b).run x y r = true :: (a.run x y r ++ b.run x y r) := rfl

private theorem run_tag (x y r k b) :
    (tag k b).run x y r = true :: ((D.num k).word ++ b.run x y r) := rfl

private theorem run_atom (x y r i) :
    (atom i).run x y r = (Code.term (Expr.atom (a := v) (Term.eval x.length r i))).word :=
  rfl

private theorem run_body (x y r xs) :
    (body xs).run x y r =
      (Code.term (antecedent (xs.map (Term.eval x.length r)))).word := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [body, run_tag, run_join, run_atom, ih]
    rfl

theorem run_rule (x y r xs h) :
    (rule xs h).run x y r =
      item (pack ⟨xs.map (Term.eval x.length r), Term.eval x.length r h⟩) := by
  rw [rule, Stream.run_append, run_tag, run_tag, run_join, run_body, run_atom]
  rfl

def pairId (i j : Term) := (i+j)*(i+j) + i
def startId : Term := .const 0
def outId (i : Term) (b : Bool) := Term.const 1 + Term.const 4*i + Term.const b.toNat

variable (m : Device)

noncomputable def stateId (t : Term) (p : m.Q) :=
  Term.const 3 + Term.const 4 * pairId t (.const (Finite.number p))
noncomputable def cellId (t i : Term) (a : Option (Simulation.Row m)) :=
  Term.const 4 + Term.const 4 * pairId t (pairId i (.const (Finite.number a)))

def cap (e : Term) := Term.length + e + Term.const 1
def span (e : Term) := cap e + e

theorem eval_cap (n r e) : Term.eval n r (cap e) = capacity n (Term.eval n r e) := rfl
theorem eval_span (n r e) : Term.eval n r (span e) = width n (Term.eval n r e) := rfl
theorem eval_start (n r) : Term.eval n r startId = 0 := rfl
theorem eval_out (n r i b) :
    Term.eval n r (outId i b) = code m (.out (Term.eval n r i) b) := rfl
theorem eval_state (n r t p) :
    Term.eval n r (stateId m t p) = code m (.state (Term.eval n r t) p) := rfl
theorem eval_cell (n r t i a) :
    Term.eval n r (cellId m t i a) =
      code m (.cell (Term.eval n r t) (Term.eval n r i) a) := rfl

noncomputable def initAt (b : Option Bool) :=
  rule [startId] (cellId m (.const 0) (Term.index 0 + Term.const 1) (some (initial m b)))

noncomputable def input : Stream :=
  .read false (.index 0) (initAt m (some false)) (initAt m (some true)) (initAt m none)

theorem run_input (x y r i) :
    (input m).run x y (i::r) = item (pack ((loadRule m i x[i]?).map (code m))) := by
  change (match x[i]? with
    | some false => (initAt m (some false)).run x y (i::r)
    | some true => (initAt m (some true)).run x y (i::r)
    | none => (initAt m none).run x y (i::r)) = _
  cases x[i]? with
  | none => exact run_rule ..
  | some b => cases b <;> exact run_rule ..

theorem run_loop (x y r) (e : Term) (p : Stream) :
    (Stream.loop e p).run x y r =
      (List.range (e.eval x.length r)).flatMap (fun i => p.run x y (i::r)) := rfl

theorem eval_const (n r k) : Term.eval n r (.const k) = k := rfl
theorem eval_here (n r i) : Term.eval n (i::r) (.index 0) = i := rfl
theorem eval_outer (n r i j) : Term.eval n (j::i::r) (.index 1) = i := rfl
theorem code_start : code m .start = 0 := rfl

end ModalEL.FP.Emit
