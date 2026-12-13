import ModalDL.Time.Target

/-! Program builders for ordinary axiom templates. Every builder
expands into the fixed primitive instruction set. -/
namespace ModalDL.Time.Build
open DL Prog
variable {s : Sig} {m : Nat}

def anchor := leaf 13
def top := leaf 0
def neg (a : Prog) := unary 4 (num 0) a
def andC (a b : Prog) := node (tag 5) a b
def orC (a b : Prog) := node (tag 14) a b
def someC (r a : Prog) := unary 6 r a
def onlyC (r a : Prog) := unary 15 r a
def ge (k r a : Prog) := unary 7 (both k r) a
def data (k p t : Prog) := leaf 9 (both p (both t k))
def every (xs : Prog) := bin .chain (tag 5) (both top xs)
def any (xs : Prog) := bin .chain (tag 14) (both (leaf 12) xs)

def centre := leaf 1 (tag 2)
def bit (i : Prog) := leaf 1 (tag 1 i)
def digit (i : Prog) := leaf 1 (tag 3 i)
def enabled (g : Prog) := leaf 1 (tag 4 g)
def fwd (r : Prog) := tag 0 r
def rev (r : Prog) := tag 1 r
def zone := tag 1
def home := tag 2
def spoke (a : Prog) := tag 3 a
def step (i : Prog) := tag 4 i
def witness (i : Prog) := tag 5 i
def object (a : Prog) := someC (rev (spoke a)) top
def named (a : Prog) := object (tag 0 a)
def via (a c : Prog) := someC (fwd (spoke (tag 0 a))) c

def sub (a b : Prog) := tag 0 (both a b)
def nonempty (a : Prog) := tag 1 a
def incl (w r : Prog) := tag 2 (both w r)
def apart (r u : Prog) := tag 3 (both r u)
def func (r : Prog) := tag 4 r
def dsub (p q : Prog) := tag 5 (both p q)
def dapart (p q : Prog) := tag 6 (both p q)
def drange (p i : Prog) := tag 7 (both p i)

def carry (r c : Prog) := array [sub c (onlyC r c), sub (neg c) (onlyC r (neg c))]

def relabel (r : Prog) := tests r.left 2 (fwd zone)
  (tests r.left 3 (tag 3) (both r.left (tag 0 r.right)))

def main (p : Prog) := tests p 0 (num 0) (tag 0 p.right)
def stored (a p : Prog) := tests p 0 (num 0) (tag 1 (both a p.right))
def shadow (g a p : Prog) := tests p 0 (num 0) (tag 2 (both g (both a p.right)))
def pool (a u : Prog) := tag 3 (both a u)
def part (g a u : Prog) := tag 4 (both g (both a u))

theorem every_eval {x xs} {cs : List (Target.C s m)} (h : Prog.run xs x = .seq Enc.concept cs) :
    (every xs).run x = Enc.concept (.every cs) := by
  simp only [every,run_bin,run_both,h,Op.run,D.fst,D.snd,D.list_seq]
  exact Enc.every cs

theorem any_eval {x xs} {cs : List (Target.C s m)} (h : Prog.run xs x = .seq Enc.concept cs) :
    (any xs).run x = Enc.concept (.any cs) := by
  simp only [any,run_bin,run_both,h,Op.run,D.fst,D.snd,D.list_seq]
  exact Enc.any cs

theorem relabel_eval {r : Role s} {x p} (h : Prog.run p x = Enc.role r) :
    (relabel p).run x = Enc.op (Target.relabel (m:=m) r) := by
  cases r <;> simp [relabel,h,Target.relabel,Enc.role,Enc.op,Enc.letter,zone,fwd,D.tag]

theorem main_eval {p : P s} {x a} (h : Prog.run a x = Enc.prop (s:=s) p) :
    (main a).run x = Enc.field (Target.main (s:=s) p) := by
  cases p <;> simp [main,h,Target.main,Enc.field,Enc.prop,D.tag]

theorem stored_eval {p : P s} {i : Fin s.names} {x a b} (g : Prog.run b x = Enc.fin i)
    (h : Prog.run a x = Enc.prop (s:=s) p) :
    (stored b a).run x = Enc.field (Target.stored (s:=s) i p) := by
  cases p <;> simp [stored,h,g,Target.stored,Enc.field,Enc.prop,D.tag]

theorem shadow_eval {p : P s} {i : Fin s.names} {z : Target.Guard s} {x a b c}
    (j : Prog.run c x = Enc.guard z) (g : Prog.run b x = Enc.fin i)
    (h : Prog.run a x = Enc.prop (s:=s) p) :
    (shadow c b a).run x = Enc.field (Target.shadow z i p) := by
  cases p <;> simp [shadow,h,g,j,Target.shadow,Enc.field,Enc.prop,D.tag]

theorem carry_eval {r : Target.Op s m} {a : Target.C s m} {x p q}
    (g : Prog.run p x = Enc.op r) (h : Prog.run q x = Enc.concept a) :
    (carry p q).run x = .seq Enc.ax (Target.carry r a) := by
  simp only [carry,sub,onlyC,neg,run_array_cons,run_array_nil,run_tag,run_both,run_node,
    run_unary,run_num,g,h]
  rfl

end ModalDL.Time.Build
