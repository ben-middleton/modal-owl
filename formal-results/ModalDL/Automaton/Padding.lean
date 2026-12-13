import ModalDL.Automaton.Scan

/-! Exponential preparation followed by a singly exponential check.
The verifier rejects before using an undersized workspace. On long
certificates the reduction is exact, irrespective of the padding bits. -/
namespace ModalDL.Time
open Prog

def pad (n : Nat) := D.num (2^(2^n))

theorem pad_mass (n) : (pad n).mass = 1+2^n := by simp [pad,D.mass,Nat.log2_two_pow]

theorem arg_bound (x : D) (k : Nat) :
    (D.pair x (pad k)).mass ≤ Level.single.tower (x.mass+k+3) := by
  rw [D.mass,pad_mass]
  refine Nat.le_trans ?_ (Level.single.sum (x.mass+k+1) 1)
  have h := Level.single.sum x.mass k
  have two : Level.single.tower 1 = 2 := rfl
  have dom := Level.single.dominates x.mass
  change 1+x.mass+(1+Level.single.tower k) ≤ _
  omega

namespace Decision
variable {P : Decision.{u}} {Q : Decision.{v}}

/-- Output stability beyond the specified space threshold is part of
the certificate. The choice of target is independent of the padding. -/
def Expands (P Q : Decision) :=
  ∃ f : Prog, ∃ p, Polynomial p ∧ ∀ x, P.legal x → ∃ y, Q.legal y ∧
    (P.yes x ↔ Q.yes y) ∧ ∀ z : D, 2^(p (P.code x).mass) ≤ z.mass →
      f.run (.pair (P.code x) z) = Q.code y

theorem Expands.time (h : P.Expands Q) :
    ∃ f : Prog, ∃ p q, Polynomial p ∧ Polynomial q ∧ ∀ x, P.legal x →
      let input := P.code x
      let arg := D.pair input (pad (p input.mass))
      ∃ y, Q.legal y ∧ (P.yes x ↔ Q.yes y) ∧ f.run arg = Q.code y ∧
        arg.mass + f.time arg + (Q.code y).mass ≤ 2^(q input.mass) := by
  obtain ⟨f,p,hp,g⟩ := h
  have k : Polynomial (fun n => n+p n+3) := .add (.add .var hp) (.const 3)
  have pol := (Polynomial.var.add f.poly).add f.poly
  obtain ⟨q,hq,bound⟩ := Level.single.absorb pol k
  refine ⟨f,p,q,hp,hq,?_⟩
  intro x hx
  obtain ⟨y,hy,ans,run⟩ := g x hx
  let n := (P.code x).mass
  let a := D.pair (P.code x) (pad (p n))
  have eq : f.run a = Q.code y := run _ (by rw [pad_mass]; exact Nat.le_add_left ..)
  refine ⟨y,hy,ans,eq,?_⟩
  have len : a.mass ≤ Level.single.tower (n+p n+3) := arg_bound _ _
  rw [← eq]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (f.bounded a).2)
    (f.bounded a).1) (Nat.le_trans (pol.mono len) (bound n))

theorem Member.expand (h : Member .single Q) (r : P.Expands Q) : Member .double P := by
  obtain ⟨f,p,hp,g⟩ := r
  obtain ⟨v,q,hq,e⟩ := h
  obtain ⟨k,hk⟩ := evaluate_poly hp (op .mass copy.left)
  let testSize := bin .le k (op .log (op .mass copy.right.left))
  let machine := test testSize (num 1)
    (after v (both (after f (both copy.left copy.right.left)) copy.right.right)) (num 0)
  have precise (x c : D) : machine.run (.pair x c) = .num 1 ↔
      2^(p x.mass) ≤ c.left.mass ∧ v.run (.pair (f.run (.pair x c.left)) c.right) = .num 1 := by
    have ne := Nat.ne_of_gt c.left.pos
    simp only [machine,run_test,testSize,run_bin,hk,run_op,run_after,run_both,run_left,
      run_copy,run_right,D.fst,D.snd,run_num,Op.run,D.number,Nat.le_log2 ne]
    split <;> simp_all only [↓reduceIte,true_and,false_and,D.num.injEq,not_false_eq_true,
      Nat.zero_ne_one] <;> first | rfl | simp_all
  have pol : Polynomial (fun n => n+p n+3) := .add (.add .var hp) (.const _)
  obtain ⟨u,hu,upper⟩ := Level.single.absorb (hq.comp f.poly) pol
  refine ⟨machine,_,(hp.add hu).add (.const 4),?_⟩
  intro x hx
  obtain ⟨y,hy,iff,stable⟩ := g x hx
  obtain ⟨sound,complete⟩ := e y hy
  constructor
  · intro c hc
    obtain ⟨len,a⟩ := (precise ..).mp hc
    rw [stable _ len] at a
    exact iff.mpr (sound _ a)
  · intro a
    obtain ⟨c,len,good⟩ := complete (iff.mp a)
    let n := (P.code x).mass
    let z := pad (p n)
    have size : 2^(p n) ≤ z.mass := by rw [pad_mass]; omega
    refine ⟨.pair z c,?_,(precise ..).mpr ⟨size,?_⟩⟩
    · have arg : (D.pair (P.code x) z).mass ≤ Level.single.tower (n + p n + 3) :=
        arg_bound _ _
      have sz := (f.bounded (.pair (P.code x) z)).1
      rw [stable z size] at sz
      have b : q (Q.code y).mass ≤ 2^(u n) :=
        Nat.le_trans (hq.mono sz) (Nat.le_trans ((hq.comp f.poly).mono arg) (upper n))
      have lim : c.mass ≤ Level.double.tower (u n) := Nat.le_trans len (Level.single.mono b)
      have base : 2^(p n) ≤ Level.double.tower (p n) :=
        Level.single.mono (Nat.le_of_lt (Nat.lt_two_pow_self))
      have m := Level.double.sum (p n) (u n)
      have l := Level.double.sum (p n+u n+1) 1
      change (D.pair z c).mass ≤ Level.double.tower (p n+u n+4)
      rw [D.mass,pad_mass]
      refine Nat.le_trans ?_ (Nat.le_trans l (Level.double.mono (by omega)))
      have w : Level.double.tower 1 = 4 := rfl
      omega
    · rw [D.fst,D.snd,stable z size]; exact good

end Decision
end ModalDL.Time
