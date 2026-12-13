import ModalDL.Automaton.Filter

namespace ModalDL.Regex.Emit
open DL Time Prog Compiler
variable {A : Type} [DecidableEq A] (g : Grammar A)

def product (xs : List A) := xs.flatMap (fun a => xs.map (Prod.mk a))

def matrix (xs : List A) := (product g.alphabet).filter (fun z => g.via xs z.1 z.2)

omit [DecidableEq A] in
theorem product_mem (a b) : (a,b) ∈ product g.alphabet := by
  simp [product,g.includes]

theorem matrix_entry (xs) (a b : A) :
    (matrix g xs).contains (a,b) = g.via xs a b := by
  rw [Bool.eq_iff_iff,List.contains_iff_mem,matrix,List.mem_filter]
  exact and_iff_right (product_mem g a b)

omit [DecidableEq A] in
theorem product_len (xs : List A) : (product xs).length = xs.length*xs.length := by
  have h (l : List A) :
      (l.flatMap (fun a => xs.map (Prod.mk a))).length = l.length*xs.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,
        ih,Nat.succ_mul,Nat.add_comm]
  exact h _

def cross (xs : Prog) := bind xs (map xs.outer (both current.outer current))
omit [DecidableEq A] in
theorem cross_eval {x} {xs : Prog} {f : A → D} {l} (e : xs.run x = D.seq f l) :
    (cross xs).run x = D.seq (Enc.pairOf f) (product l) :=
  bind_to e (fun _ _ => map_to (a:=f) e (fun _ _ => rfl))

def startTable (xs rs : Prog) :=
  select (cross xs)
    (orB (eqB current.left current.right)
      (contains rs.outer (both current.right (array [current.left]))))

def entry (t a b : Prog) := contains t (both a b)
def stepTable :=
  let xs := copy.right.left
  let t := copy.right.right.outer
  let i := copy.left.outer
  let a := current.left
  let b := current.right
  both xs (select (cross xs)
    (orB (entry t a b) (andB (entry t a i) (entry t i b))))

variable {f : A → D} (inj : ∀ a b, f a = f b ↔ a=b)
include inj

theorem start_eval {x} {xs rs : Prog}
    (e : xs.run x = D.seq f g.alphabet) (h : rs.run x = D.seq (rule f) g.rules) :
    (startTable xs rs).run x = D.seq (Enc.pairOf f) (matrix g []) := by
  refine select_eval (cross_eval e) ?_
  intro z _
  rw [Grammar.via]
  refine or_eval (eq_eval inj rfl rfl) (contains_eval (rule_inj inj) ?_ rfl)
  exact h

theorem entry_eval {x} {p a b : Prog} {xs i j}
    (h : p.run x = D.seq (Enc.pairOf f) (matrix g xs))
    (u : a.run x = f i) (v : b.run x = f j) :
    (entry p a b).run x = switch (g.via xs i j) := by
  rw [← matrix_entry]
  unfold entry
  apply contains_eval (pair_inj inj) h
  exact pair_congr u v

def tabCode (f : A → D) (xs : List A) :=
  D.pair (.seq f g.alphabet) (.seq (Enc.pairOf f) (matrix g xs))

theorem step_eval (xs : List A) (i) :
    stepTable.run (.pair (f i) (tabCode g f xs)) = tabCode g f (i::xs) := by
  refine pair_congr rfl (select_eval (cross_eval (f:=f) rfl) ?_)
  intro z _
  rw [Grammar.via]
  exact or_eval (entry_eval g inj rfl rfl rfl)
    (and_eval (entry_eval g inj rfl rfl rfl) (entry_eval g inj rfl rfl rfl))

end ModalDL.Regex.Emit
