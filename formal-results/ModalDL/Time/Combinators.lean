import ModalDL.Time.Program

namespace ModalDL.Time
open DL
namespace Prog

def num (n : Nat) := lit (.num n)
def left (f : Prog) := after (prim .left) f
def right (f : Prog) := after (prim .right) f
def op (o : Op) (a : Prog) := after (prim o) a
def bin (o : Op) (a b : Prog) := op o (both a b)
def node (h a b : Prog) := both h (both a b)
def tag (k : Nat) (p : Prog := num 0) := both (num k) p
def leaf (k : Nat) (p : Prog := num 0) := node (tag k p) (num 0) (num 0)
def unary (k : Nat) (p c : Prog) := node (tag k p) c (num 0)
def tests (a : Prog) (k : Nat) (f g : Prog) := test a (num k) f g
def save (a b : Prog) := after b (both copy a)
def outer (p : Prog) := after p copy.left
def current := copy.right
def map (xs f : Prog) := save xs (each f)
def bind (xs f : Prog) := op .concat (map xs f)
def append (x y : Prog) := bin .append x y
def array : List Prog → Prog
  | [] => num 0
  | x::xs => both x (array xs)

@[simp] theorem run_copy (x) : copy.run x = x := rfl
@[simp] theorem run_lit (a x) : (lit a).run x = a := rfl
@[simp] theorem run_num (n x) : (num n).run x = .num n := rfl
@[simp] theorem run_left (a : Prog) (x) : a.left.run x = (a.run x).left := rfl
@[simp] theorem run_right (a : Prog) (x) : a.right.run x = (a.run x).right := rfl
@[simp] theorem run_after (g f x) : (after g f).run x = g.run (f.run x) := rfl
@[simp] theorem run_both (a b x) : (both a b).run x = .pair (a.run x) (b.run x) := rfl
@[simp] theorem run_node (h a b x) :
    (node h a b).run x = .node (h.run x) (a.run x) (b.run x) := rfl
@[simp] theorem run_tag (k p x) : (tag k p).run x = .tag k (p.run x) := rfl
@[simp] theorem run_leaf (k p x) :
    (leaf k p).run x = .node (.tag k (p.run x)) (.num 0) (.num 0) := rfl
@[simp] theorem run_unary (k p a x) :
    (unary k p a).run x = .node (.tag k (p.run x)) (a.run x) (.num 0) := rfl
@[simp] theorem run_test (a b f g x) :
    (test a b f g).run x = if a.run x = b.run x then f.run x else g.run x := rfl
@[simp] theorem run_tests (a k f g x) :
    (tests a k f g).run x = if a.run x = .num k then f.run x else g.run x := rfl
@[simp] theorem run_op (o a x) : (op o a).run x = o.run (a.run x) := rfl
@[simp] theorem run_bin (o a b x) :
    (bin o a b).run x = o.run (.pair (a.run x) (b.run x)) := rfl
@[simp] theorem run_save (a b x) : (save a b).run x = b.run (.pair x (a.run x)) := rfl
@[simp] theorem run_outer (a x y) : (outer a).run (.pair x y) = a.run x := rfl
@[simp] theorem run_current (x y) : current.run (.pair x y) = y := rfl
@[simp] theorem run_array_nil (x) : (array []).run x = .num 0 := rfl
@[simp] theorem run_array_cons (x a l) :
    (array (a::l)).run x = .pair (a.run x) ((array l).run x) := rfl

variable {I J : Type}
theorem map_eval (x : D) (xs f : Prog) (a : I → D) (l : List I) (b : I → D)
    (h : xs.run x = .seq a l) (g : ∀ i ∈ l, f.run (.pair x (a i)) = b i) :
    (map xs f).run x = .seq b l := by
  change D.seq (fun y => f.run (.pair x y)) (xs.run x).list = _
  rw [h,D.list_seq,D.seq_map]
  clear h
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [D.seq,D.seq,g i (List.mem_cons_self ..)]
    exact congrArg (D.pair _) (ih (fun j e => g j (List.mem_cons_of_mem _ e)))

theorem map_to {x : D} {xs f : Prog} {a : I → D} {l : List I}
    {b : J → D} {k : I → J} (h : xs.run x = .seq a l)
    (g : ∀ i ∈ l, f.run (.pair x (a i)) = b (k i)) :
    (map xs f).run x = .seq b (l.map k) := by
  rw [D.seq_map]
  exact map_eval x xs f a l _ h g

theorem concat_eval (k : I → List J) (b : J → D) (l : List I) :
    Op.concat.run (.seq (fun i => D.seq b (k i)) l) = .seq b (l.flatMap k) := by
  rw [Op.run,D.list_seq,D.join]
  have eq : ((l.map (fun i => D.seq b (k i))).flatMap D.list) = (l.flatMap k).map b := by
    induction l <;> simp [*]
  rw [eq,D.seq_id]

theorem bind_to {x : D} {xs f : Prog} {a : I → D} {l : List I}
    {b : J → D} {k : I → List J} (h : xs.run x = .seq a l)
    (g : ∀ i ∈ l, f.run (.pair x (a i)) = .seq b (k i)) :
    (bind xs f).run x = .seq b (l.flatMap k) := by
  rw [bind,run_op,map_eval x xs f a l (fun i => .seq b (k i)) h g,concat_eval]

theorem app_eval {x : D} {f g : Prog} {a : I → D} {l r}
    (h : f.run x = .seq a l) (e : g.run x = .seq a r) :
    (append f g).run x = .seq a (l++r) := by
  simp only [append,run_bin,Op.run,D.fst,D.snd,h,e,D.list_seq,← List.map_append,D.seq_id]

theorem seq_get (a : I → D) (l : List I) (i : Fin l.length) :
    Op.get.run (.pair (.num i) (.seq a l)) = a (l.get i) := by
  simp [Op.run,List.getElem?_eq_getElem,i.isLt,List.get_eq_getElem]

theorem seq_len (a : I → D) (l : List I) :
    Op.length.run (.seq a l) = .num l.length := by simp [Op.run]

end Prog
end ModalDL.Time
