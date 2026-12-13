import ModalDL.Time.Instructions

/-! A bounded structural recursion instruction. A visit can retain its
two computed children and add a linear amount of syntax in the context
and the current subtree. This permits copying the original subtrees
and prevents repeated doubling of computed children. -/
namespace ModalDL.Time
open D

def frame (env tree a b : D) := pair (pair env tree) (pair a b)

def budget (env tree a b : D) := a.mass+b.mass+128*(env.mass+tree.mass)

def fit (limit : Nat) (z : D) : D :=
  if z.mass ≤ limit then z else num 0

def sweep (step : D → D) (env : D) : D → D
  | .pair h (.pair x y) =>
    let a := sweep step env x
    let b := sweep step env y
    let t := node h x y
    fit (budget env t a b) (step (frame env t a b))
  | _ => .num 0

def sweepCost (step : D → D) (time : D → Nat) (env : D) : D → Nat
  | .pair h (.pair x y) =>
    let a := sweep step env x
    let b := sweep step env y
    let t := node h x y
    let arg := frame env t a b
    sweepCost step time env x + sweepCost step time env y +
      time arg + 1 + arg.mass + (step arg).mass
  | _ => 1

theorem fit_bound (z : D) (k) (h : 0 < k) : (fit k z).mass ≤ k := by
  rw [fit]
  split
  · assumption
  · rw [D.zero]; exact h

theorem sweep_node (step : D → D) (env h x y a b z : D)
    (l : sweep step env x = a) (r : sweep step env y = b)
    (e : step (frame env (node h x y) a b) = z)
    (ok : z.mass ≤ budget env (node h x y) a b) :
    sweep step env (node h x y) = z := by
  unfold node
  rw [sweep]
  rw [l,r,e,fit,if_pos ok]

theorem sweep_space (step : D → D) (env : D) (n : Nat) (t : D)
    (h : env.mass+t.mass ≤ n) : (sweep step env t).mass ≤ t.mass*(1+128*n) := by
  induction t using sweep.induct step env with
  | case1 k x y ih jh =>
    let a := sweep step env x
    let b := sweep step env y
    let t := node k x y
    change env.mass+t.mass ≤ n at h
    have sum : t.mass = 1+k.mass+(1+x.mass+y.mass) := rfl
    have l := ih (by omega)
    have r := jh (by omega)
    rw [sweep]
    apply Nat.le_trans (fit_bound _ _ (by unfold budget; have := env.pos; omega))
    change a.mass+b.mass+128*(env.mass+t.mass) ≤ t.mass*_
    rw [sum,Nat.add_mul,Nat.add_mul (1+x.mass),Nat.add_mul 1 x.mass,Nat.one_mul]
    unfold a b; omega
  | case2 t _ =>
    rw [sweep,D.zero]
    exact Nat.le_trans t.pos (Nat.le_mul_of_pos_right _ (by omega))
    assumption

def frameSpace (n : Nat) := 3+n+n*(1+128*n)+n*(1+128*n)
def visitBound (p : Nat → Nat) (n : Nat) := 1+frameSpace n+2*p (frameSpace n)
def sweepBound (p : Nat → Nat) (n : Nat) := n*visitBound p n

theorem frame_poly : Polynomial frameSpace := by
  unfold frameSpace
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

theorem sweep_poly {p} (h : Polynomial p) : Polynomial (sweepBound p) :=
  .mul .var (.add (.add (.const _) frame_poly) (.mul (.const _) (h.comp frame_poly)))

theorem sweep_time (step : D → D) (time : D → Nat) {p : Nat → Nat} (poly : Polynomial p)
    (h : ∀ x, (step x).mass ≤ p x.mass ∧ time x ≤ p x.mass)
    (env : D) (n : Nat) (t : D) (g : env.mass+t.mass ≤ n) :
    sweepCost step time env t ≤ t.mass*visitBound p n := by
  induction t using sweep.induct step env with
  | case1 k x y ih jh =>
    let arg := frame env (node k x y) (sweep step env x) (sweep step env y)
    have sum : (node k x y).mass = 1+k.mass+(1+x.mass+y.mass) := rfl
    change env.mass + (node k x y).mass ≤ n at g
    have space : arg.mass ≤ frameSpace n := by
      have sub (a : D) (e : env.mass+a.mass ≤ n) :
          (sweep step env a).mass ≤ n*(1+128*n) :=
        Nat.le_trans (sweep_space step env n a e) (Nat.mul_le_mul_right _ (by omega))
      have := sub x (by omega)
      have := sub y (by omega)
      simp only [arg,frame,D.mass,frameSpace]
      omega
    have ts := Nat.le_trans (h arg).1 (poly.mono space)
    have tc := Nat.le_trans (h arg).2 (poly.mono space)
    have k' : time arg+1+arg.mass+(step arg).mass ≤ visitBound p n := by
      unfold visitBound; omega
    have := ih (by omega)
    have := jh (by omega)
    rw [sweepCost]
    change sweepCost step time env x + sweepCost step time env y + time arg + 1 +
      arg.mass + (step arg).mass ≤ (node k x y).mass*_
    rw [sum,Nat.add_mul,Nat.add_mul (1+x.mass),Nat.add_mul 1 x.mass,Nat.one_mul]
    omega
  | case2 t _ =>
    rw [sweepCost]
    exact Nat.le_trans t.pos (Nat.le_mul_of_pos_right _ (by unfold visitBound; omega))
    assumption

end ModalDL.Time
