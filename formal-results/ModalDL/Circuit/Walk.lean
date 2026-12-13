import ModalDL.Circuit.Repeat

/-! A stack of pending visits and combines, and a separate stack of
return values, implement the postorder sweep. Returned values are
subject to exactly the same budget as the source evaluation. -/
namespace ModalDL.Circuit.Walk
open Time

def visit (t : D) := D.pair (.num 0) t
def done (t : D) := D.pair (.pair (.num 0) (.num 0)) t
def push (e w s : D) := D.node e w s
def request (e t w s : D) := push e (.pair (visit t) w) s

def extend (e t w s : D) :=
  request e t.right.left (.pair (visit t.right.right) (.pair (done t) w)) s

def finish (f : D → D) (e t w s : D) :=
  let a := s.right.left
  let b := s.left
  let z := fit (budget e t a b) (f (frame e t a b))
  push e w (.pair z s.right.right)

def step (f : D → D) (i : D) : Word :=
  let e := i.left
  let w := i.right.left
  let s := i.right.right
  let t := w.left.right
  if shape w then
    if shape w.left.left then true::(finish f e t w.right s).word
    else if shape t.right then true::(extend e t w.right s).word
    else true::(push e w.right (.pair (.num 0) s)).word
  else false::s.left.word

theorem body {f : D → D} (h : computes f) : Fast D.word (step f) := by
  have g := Fast.reflD
  have e := g.leftD
  have w := g.rightD.leftD
  have s := g.rightD.rightD
  have t := w.leftD.rightD
  have a := s.rightD.leftD
  have b := s.leftD
  have z := h.apply ((e.fork t).fork (a.fork b))
  have c : Fast D.word (fun _ => bin 128) := Fast.const _ _
  have p := (a.mass.fromUnary.plus b.mass.fromUnary).plus
    (c.times (e.mass.fromUnary.plus t.mass.fromUnary))
  have stop := e.fork (w.rightD.fork ((z.fit p).fork s.rightD.rightD))
  have zero := Fast.nil D.word
  have d := ((zero.fork zero).fork t).fork w.rightD
  have l := (zero.fork t.rightD.leftD).fork ((zero.fork t.rightD.rightD).fork d)
  have go := e.fork (l.fork s)
  have leaf := e.fork (w.rightD.fork (zero.fork s))
  exact w.isPair.cond
    (w.leftD.leftD.isPair.cond (stop.cons true)
      (t.rightD.isPair.cond (go.cons true) (leaf.cons true)))
    (s.leftD.cons false)

def rate (n : Nat) := 50+140*n
def room (n : Nat) (t w s : D) := 4*(2+n+w.mass+s.mass+t.mass*rate n)

theorem start (n : Nat) (e t w s : D) (u : e.mass+t.mass≤n) :
    (request e t w s).word.length ≤ room n t w s := by
  apply Nat.le_trans (D.word_size _)
  have h := Nat.mul_le_mul_left t.mass (show 4 ≤ rate n by unfold rate; omega)
  have := t.pos
  simp only [room,request,push,D.node,visit,D.mass,Nat.log2_zero]
  omega

theorem on_leaf (f : D → D) (n : Nat) (e t w s : D)
    (u : e.mass+t.mass≤n) (k : shape t.right=false) :
    Chain D.word (step f) (room n t w s) (true::(request e t w s).word) 1
      (true::(push e w (.pair (.num 0) s)).word) := by
  apply Chain.next (request e t w s) (start _ _ _ _ _ u)
  cases t with
  | num => exact .refl _
  | pair a b => cases b with
    | num => exact .refl _
    | pair => contradiction

theorem portions (n : Nat) (e h x y w s a b : D)
    (u : e.mass+(D.node h x y).mass≤n)
    (l : a.mass ≤ x.mass*(1+128*n)) (r : b.mass ≤ y.mass*(1+128*n)) :
    let t := D.node h x y
    let v := D.pair (done t) w
    room n x (.pair (visit y) v) s ≤ room n t w s ∧
    room n y v (.pair a s) ≤ room n t w s ∧
    (push e v (.pair b (.pair a s))).word.length ≤ room n t w s := by
  dsimp only
  have eqn : (D.node h x y).mass = 1+h.mass+(1+x.mass+y.mass) := rfl
  rw [eqn] at u
  have ax : a.mass ≤ x.mass * rate n :=
    Nat.le_trans l (Nat.mul_le_mul_left _ (by unfold rate; omega))
  have by' : b.mass ≤ y.mass * rate n :=
    Nat.le_trans r (Nat.mul_le_mul_left _ (by unfold rate; omega))
  refine ⟨?_,?_,Nat.le_trans (D.word_size _) ?_⟩ <;>
    simp only [room,push,D.node,visit,done,D.mass,Nat.log2_zero,Nat.add_mul,Nat.one_mul] <;>
    have : 50+140*n=rate n := rfl
  all_goals omega

end ModalDL.Circuit.Walk
