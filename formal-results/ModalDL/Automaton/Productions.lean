import ModalDL.Automaton.Reach

namespace ModalDL.Regex.Emit
open DL Time Prog Compiler
variable {A : Type} [DecidableEq A] (g : Grammar A) (f : A → D)

def entries (z : A → E A) := D.seq (fun a => E.code f (z a)) g.alphabet
def directory := D.pair (data g f) (D.seq (Enc.pairOf f) (matrix g g.alphabet))
def state (z : A → E A) := D.pair (directory g f) (entries g f z)

def alphabet (v : Prog) := v.left.left.left
def rules (v : Prog) := v.left.left.right
def lookup (v a : Prog) := bin .get (bin .index a (alphabet v)) v.right
def same (v a b : Prog) :=
  let t := v.left.right
  andB (entry t a b) (entry t b a)

def letters (v a : Prog) := select (alphabet v) (same v.outer a.outer current)
def words (v a : Prog) :=
  map (select (rules v) (same v.outer a.outer current.left)) current.right

def isFirst (v a w : Prog) :=
  tests w 0 (num 0) (same v a w.left)

def isLast (v a w : Prog) := isFirst v a (reverseList w)
def prefixOf (w : Prog) := reverseList (reverseList w).right

def transitive (v a : Prog) :=
  anyB (words v a) (andB (andB (eqB (op .length current) (num 2))
    (isFirst v.outer a.outer current)) (isLast v.outer a.outer current))

variable {g f} {v w a : Prog} {x : D} {z : A → E A} {r : A}
structure At (g : Grammar A) (f : A → D) (z : A → E A) (v : Prog) (x : D) : Prop where
  inj : ∀ a b, f a = f b ↔ a=b
  stateEq : v.run x = state g f z

namespace At
variable (h : At g f z v x)
include h

theorem outer (y) : At g f z v.outer (.pair x y) := ⟨h.inj,h.stateEq⟩

theorem alpha : (alphabet v).run x = .seq f g.alphabet := by
  rw [alphabet,run_left,run_left,run_left,h.stateEq]; rfl

theorem rules_eq : (rules v).run x = .seq (rule f) g.rules := by
  rw [rules,run_right,run_left,run_left,h.stateEq]; rfl

theorem lookup_eval (e : a.run x = f r) : (lookup v a).run x = E.code f (z r) := by
  rw [lookup,run_bin,run_bin,e,h.alpha,run_right,h.stateEq,state,D.snd,entries,Op.run,
    D.fst,D.snd,D.list_seq,idx_map _ h.inj]
  have k := List.idxOf_lt_length (g.includes r)
  have t := seq_get (fun a => E.code f (z a)) g.alphabet ⟨_,k⟩
  rw [at_idx (g.includes r)] at t
  exact t

theorem same_eval {b : Prog} {s} (e : a.run x = f r) (j : b.run x = f s) :
    (same v a b).run x = switch (g.equivalent r s) := by
  have m : v.left.right.run x = D.seq (Enc.pairOf f) (matrix g g.alphabet) := by
    rw [run_right,run_left,h.stateEq]; rfl
  exact and_eval (entry_eval g h.inj m e j) (entry_eval g h.inj m j e)

theorem letters_eval (e : a.run x = f r) :
    (letters v a).run x = D.seq f (g.letters r) :=
  select_eval h.alpha (fun _ _ => (h.outer _).same_eval (a:=a.outer) e rfl)

theorem words_eval (e : a.run x = f r) :
    (words v a).run x = D.seq (D.seq f) (g.words r) :=
  map_to (select_eval h.rules_eq (p:=fun s => g.equivalent r s.1)
    (fun _ _ => (h.outer _).same_eval (a:=a.outer) e rfl)) (fun _ _ => rfl)

theorem first_eval {l} (e : a.run x = f r) (u : w.run x = D.seq f l) :
    (isFirst v a w).run x = switch (g.first r l) := by
  rw [isFirst,run_tests,u]
  cases l with
  | nil => rfl
  | cons j l =>
    rw [if_neg (by simp [D.seq])]
    exact h.same_eval e (b:=w.left) (s:=j) (by rw [run_left,u]; rfl)

theorem last_eval {l} (e : a.run x = f r) (u : w.run x = D.seq f l) :
    (isLast v a w).run x = switch (g.last r l) := by
  have k := h.first_eval e (reverse_eval u)
  rw [Grammar.first,List.head?_reverse] at k
  exact k

theorem trans_eval (e : a.run x = f r) :
    (transitive v a).run x = switch (g.transitive r) := by
  refine any_eval (h.words_eval e) ?_
  intro u _
  refine and_eval (and_eval ?_ ((h.outer _).first_eval (a:=a.outer) e rfl))
    ((h.outer _).last_eval (a:=a.outer) e rfl)
  rw [eqB,run_test,run_op,run_current,seq_len,run_num]
  by_cases k : u.length = 2
  · simp [k,switch]
  · have q : (u.length == 2) = false := by simp [k]
    simp [k,q,switch]

end At

end ModalDL.Regex.Emit
