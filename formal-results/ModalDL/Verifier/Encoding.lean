import ModalDL.Verifier.Masks

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {m n : Nat} {C : Type} {f : C → D}
  {x : D} {p : Prog}

namespace Code
def edge (e : Edge) : D := .pair e.1 e.2
def arrow (f : C → D) (a : Arrow C Edge) : D :=
  .pair (f a.dest) (.pair (edge a.edge) (switch a.joint))
def star (f : C → D) (z : Star C Edge) : D := .pair (f z.src) (.seq (arrow f) z.list)
def tint (c : Class D n) : D := .pair c.raw (.pair (Enc.fin c.colour) (Enc.fin c.number))
def size : Size → D
  | .few k => .num k
  | .many => .pair (.num 0) (.num 0)
abbrev Record (n : Nat) := Star (Class D n) Edge × Size
abbrev Sheet (n : Nat) := List (Record n)
def entry (z : Record n) := D.pair (star tint z.1) (size z.2)
def decorated (z : Record n × D) := D.pair (entry z.1) z.2

theorem tint_inj (a b : Class D n) : tint a=tint b ↔ a=b := by
  cases a; cases b; simp [tint,Enc.fin_inj]
theorem edge_inj (a b : Edge) : edge a=edge b ↔ a=b := by
  cases a; cases b; simp [edge]
theorem size_inj (a b : Size) : size a=size b ↔ a=b := by
  cases a <;> cases b <;> simp [size]

end Code

def strip (z : Prog) :=
  both z.left.left (map z.right (both current.left.left current.right))
def reflex (u : Prog) := both u (both (reflexive u) yes)
def rowOf (z : Prog) := both (reflex z.left) z.right

theorem strip_eval {z : Star (Class D n) Edge} (h : p.run x=Code.star Code.tint z) :
    (strip p).run x=Code.star id (z.map Class.raw) :=
  Compiler.pair_congr (fst (fst h)) (map_to (snd h) (fun _ _ => rfl))

theorem row_eval {z : Local} (h : p.run x=Code.star id z) :
    (rowOf p).run x=.seq (Code.arrow id) (row z) := by
  rw [rowOf,run_both,reflex,run_both,run_both,reflexive,run_both,fst h,snd h]
  rfl

theorem entry_ok {z : Code.Record n} (h : p.run x=Code.entry z) :
    p.left.run x=Code.star Code.tint z.1 := fst h

theorem raw {z : Class D n} (h : p.run x=Code.tint z) : p.left.run x=z.raw := fst h
theorem dest {a : Arrow C Edge} (h : p.run x=Code.arrow f a) : p.left.run x=f a.dest := fst h
theorem edge {a : Arrow C Edge} (h : p.run x=Code.arrow f a) : p.right.left.run x=Code.edge a.edge :=
  fst (snd h)
theorem joint {a : Arrow C Edge} (h : p.run x=Code.arrow f a) : Yes p.right.right x (a.joint=true) :=
  isTrue (snd (snd h))
theorem source {z : Star C Edge} (h : p.run x=Code.star f z) : p.left.run x=f z.src := fst h
theorem arrows {z : Star C Edge} (h : p.run x=Code.star f z) :
    p.right.run x=.seq (Code.arrow f) z.list := snd h

def single (p : Prog) := negate (eq p.right.right no)
theorem single_eval {z : Class D n} (h : p.run x=Code.tint z) : Yes (single p) x (Class.one z) :=
  ((equal (snd (snd h)) (show no.run x=.num 0 from rfl)).not).congr
    (by simp [Class.one,Enc.fin])

end ModalDL.Verifier
