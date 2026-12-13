import ModalDL.Automaton.Productions

namespace ModalDL.Regex.Emit
open DL Time Prog Compiler
variable {A : Type} {f : A → D} {w a b v : Prog} {x : D} {z : A → E A}

def alt (p q : Prog) := node (tag 3) p q
def cat (p q : Prog) := node (tag 4) p q
def star (p : Prog) := unary 5 (num 0) p
def union (xs : Prog) := bin .chain (tag 3) (both (leaf 0) xs)
def word (v xs : Prog) := bin .chain (tag 4) (both (leaf 1) (map xs (lookup v.outer current)))

theorem union_eval {l : List (E A)} (h : a.run x = .seq (E.code f) l) :
    (union a).run x = E.code f (E.union l) := by
  rw [union,run_bin,run_both,h,Op.run,D.fst,D.snd,D.fst,D.snd,D.list_seq]
  exact E.union_chain f l

theorem tail_eval {l} (h : w.run x = .seq f l) :
    w.right.run x = D.seq f l.tail := by
  rw [run_right,h]
  cases l <;> rfl

theorem prefix_eval {l} (h : w.run x = .seq f l) :
    (prefixOf w).run x = D.seq f l.dropLast := by
  simpa only [List.tail_reverse,List.reverse_reverse] using
    reverse_eval (tail_eval (reverse_eval h))

def base (v a : Prog) :=
  alt (union (map (letters v a) (leaf 2 current)))
      (union (map (words v a) (word v.outer current)))

def heads (v a : Prog) :=
  union (map (select (words v a) (isLast v.outer a.outer current))
    (word v.outer (prefixOf current)))

def tails (v a : Prog) :=
  union (map (select (words v a) (isFirst v.outer a.outer current))
    (word v.outer current.right))

def close (p d s t : Prog) :=
  let k := cat (star p) (cat d (star s))
  tests t 1 (cat k (star k)) k

def expand (v a : Prog) := close (heads v a) (base v a) (tails v a) (transitive v a)
def stage (v : Prog) := both v.left (map (alphabet v) (expand v.outer current))

theorem alt_eval_code {e r}
    (h : a.run x = E.code f e) (k : b.run x = E.code f r) :
    (alt a b).run x = E.code f (e.alt r) := pair_congr rfl (pair_congr h k)

theorem close_eval {p d s t : Prog} {e r q m}
    (u : p.run x = E.code f e) (y : d.run x = E.code f r)
    (i : s.run x = E.code f q) (o : t.run x = switch m) :
    (close p d s t).run x = E.code f (Regex.close e r q m) := by
  cases m <;> simp only [close,cat,star,run_tests,run_node,run_unary,u,y,i,o] <;> rfl

namespace At
variable [DecidableEq A] {g : Grammar A} {r : A} (h : At g f z v x)
include h

theorem word_eval {l} (e : w.run x = .seq f l) :
    (word v w).run x = E.code f (E.word z l) := by
  have eq : (map w (lookup v.outer current)).run x = D.seq (fun a => E.code f (z a)) l :=
    map_eval _ _ _ _ _ _ e (fun _ _ => (h.outer _).lookup_eval rfl)
  rw [word,run_bin,run_both,eq,Op.run,D.fst,D.snd,D.fst,D.snd,D.list_seq]
  exact E.word_chain f z l

theorem base_eval (e : a.run x = f r) :
    (base v a).run x = E.code f (g.base z r) :=
  alt_eval_code (union_eval (map_to (h.letters_eval e) (fun _ _ => rfl)))
    (union_eval (map_to (h.words_eval e) (fun _ _ => (h.outer _).word_eval rfl)))

theorem heads_eval (e : a.run x = f r) :
    (heads v a).run x = E.code f (g.heads z r) := by
  refine union_eval (map_to (select_eval (h.words_eval e) ?_) ?_)
  · exact fun _ _ => (h.outer _).last_eval (a:=a.outer) e rfl
  · exact fun _ _ => (h.outer _).word_eval (prefix_eval rfl)

theorem tails_eval (e : a.run x = f r) :
    (tails v a).run x = E.code f (g.tails z r) := by
  refine union_eval (map_to (select_eval (h.words_eval e) ?_) ?_)
  · exact fun _ _ => (h.outer _).first_eval (a:=a.outer) e rfl
  · exact fun _ _ => (h.outer _).word_eval (tail_eval (w:=current) rfl)

theorem expand_eval (e : a.run x = f r) :
    (expand v a).run x = E.code f (g.next z r) :=
  close_eval (h.heads_eval e) (h.base_eval e) (h.tails_eval e) (h.trans_eval e)

theorem stage_eval : (stage v).run x = state g f (g.next z) := by
  rw [stage,run_both,run_left,h.stateEq]
  exact pair_congr rfl (map_eval _ _ _ _ _ _ h.alpha (fun r _ => (h.outer _).expand_eval rfl))

end At
end ModalDL.Regex.Emit
