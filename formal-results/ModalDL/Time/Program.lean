import ModalDL.Time.Iteration

/-! A first-order program algebra on finite binary trees. There is no
constructor lifting arbitrary Lean functions to instructions. A map
invokes its body once per input element. A sweep evaluates its children
once each. Time counts both calls and data movement, assigning a quartic
allowance to primitive operations such as duplicate elimination. -/
namespace ModalDL.Time
open DL D

inductive Prog
  | copy
  | lit (a : D)
  | prim (o : Op)
  | both (f g : Prog)
  | after (g f : Prog)
  | test (a b yes no : Prog)
  | each (f : Prog)
  | fold (f : Prog)
  | loop (f : Prog)

namespace Prog

def run : Prog → D → D
  | .copy, x => x
  | .lit a, _ => a
  | .prim o, x => o.run x
  | .both f g, x => pair (f.run x) (g.run x)
  | .after g f, x => g.run (f.run x)
  | .test a b f g, x => if a.run x = b.run x then f.run x else g.run x
  | .each f, x => D.seq (fun y => f.run (pair x.left y)) x.right.list
  | .fold f, x => sweep f.run x.left x.right
  | .loop f, x => iterate f.run x.mass x.left.list.length x.right

def charge (n : Nat) := (1+n)^4

def time : Prog → D → Nat
  | .copy, x => 1+x.mass
  | .lit a, _ => 1+a.mass
  | .prim _, x => charge x.mass
  | .both f g, x => 1+x.mass+f.time x+g.time x
  | .after g f, x => 1+f.time x+g.time (f.run x)
  | .test a b f g, x =>
      1+x.mass+a.time x+b.time x+(a.run x).mass+(b.run x).mass+
        (if a.run x=b.run x then f.time x else g.time x)
  | .each f, x => 1+x.mass+total (fun y => 1+x.mass+f.time (pair x.left y)) x.right.list
  | .fold f, x => 1+x.mass+sweepCost f.run f.time x.left x.right
  | .loop f, x => 1+x.mass+iterateCost f.run f.time x.mass x.left.list.length x.right

def bound : Prog → Nat → Nat
  | .copy, n => 1+n
  | .lit a, _ => 1+a.mass
  | .prim _, n => cap n+charge n
  | .both f g, n => 1+n+f.bound n+g.bound n
  | .after g f, n => 1+f.bound n+g.bound (f.bound n)
  | .test a b f g, n => 1+n+2*a.bound n+2*b.bound n+f.bound n+g.bound n
  | .each f, n => 1+n+n*(1+n+f.bound (1+2*n))
  | .fold f, n => 1+n+sweepBound f.bound (2*n)+n*(1+128*(2*n))
  | .loop f, n => 1+n+(1+n*(1+2*f.bound n))

theorem poly (f : Prog) : Polynomial f.bound := by
  induction f with
  | copy => exact .add (.const _) .var
  | lit a => exact .const (1+a.mass)
  | prim => exact cap_poly.add ((Polynomial.add (.const 1) .var).power 4)
  | both _ _ a b => exact .add (.add (.add (.const _) .var) a) b
  | after _ _ b a => exact .add (.add (.const _) a) (b.comp a)
  | test _ _ _ _ a b c d =>
    exact .add (.add (.add (.add (.add (.const _) .var) (.mul (.const _) a))
      (.mul (.const _) b)) c) d
  | each _ h =>
    exact .add (.add (.const _) .var)
      (.mul .var (.add (.add (.const _) .var) (h.comp (.add (.const _) (.mul (.const _) .var)))))
  | fold _ h =>
    exact .add (.add (.add (.const _) .var)
      ((sweep_poly h).comp (.mul (.const _) .var)))
      (.mul .var (.add (.const _) (.mul (.const _) (.mul (.const _) .var))))
  | loop _ h =>
    exact .add (.add (.const _) .var)
      (.add (.const _) (.mul .var (.add (.const _) (.mul (.const _) h))))

theorem bounded (f : Prog) (x : D) : (f.run x).mass ≤ f.bound x.mass ∧ f.time x ≤ f.bound x.mass := by
  induction f generalizing x with
  | copy | lit => simp only [run,time,bound] <;> omega
  | prim o =>
    have := o.bound x
    simp only [run,time,bound]; omega
  | both f g ih jh =>
    obtain ⟨_,_⟩ := ih x
    obtain ⟨_,_⟩ := jh x
    simp only [run,time,bound,mass]; omega
  | after g f jh ih =>
    obtain ⟨a,b⟩ := ih x
    have := g.poly.mono a
    obtain ⟨_,_⟩ := jh (f.run x)
    simp only [run,time,bound]; omega
  | test a b f g ha hb hf hg =>
    obtain ⟨_,_⟩ := ha x
    obtain ⟨_,_⟩ := hb x
    obtain ⟨_,_⟩ := hf x
    obtain ⟨_,_⟩ := hg x
    simp only [run,time,bound]
    split <;> omega
  | each f ih =>
    have l := Nat.le_trans x.right.length_le x.right_le
    have step (y : D) (h : y ∈ x.right.list) :
        f.bound (pair x.left y).mass ≤ f.bound (1+2*x.mass) := by
      apply f.poly.mono
      have := Nat.le_trans (D.item_le h) x.right_le
      have := x.left_le
      rw [mass]; omega
    constructor
    · exact seq_bound _ l (fun y h => Nat.le_trans (ih _).1
        (add_left (step y h)))
    · exact Nat.add_le_add_left (list_bound l (fun y h =>
        Nat.add_le_add_left (Nat.le_trans (ih _).2 (step y h)) _)) _
  | fold f ih =>
    have l : x.left.mass + x.right.mass ≤ 2*x.mass := by
      have := x.left_le; have := x.right_le; omega
    have t := sweep_time _ _ f.poly ih _ _ _ l
    have a := Nat.le_trans (sweep_space f.run _ _ _ l)
      (Nat.mul_le_mul_right _ x.right_le)
    have := Nat.le_trans t (Nat.mul_le_mul_right _ (show x.right.mass ≤ 2*x.mass by omega))
    simp only [run,time,bound,sweepBound]
    omega
  | loop f ih =>
    obtain ⟨a,b⟩ := iterate_bound _ _ f.poly ih x.mass x.left.list.length x.right x.right_le
    have := Nat.mul_le_mul_right (1+2*f.bound x.mass)
      (Nat.le_trans x.left.length_le x.left_le)
    simp only [run,time,bound]
    omega

end Prog
end ModalDL.Time
