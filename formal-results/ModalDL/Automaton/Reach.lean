import ModalDL.Automaton.Matrix

namespace ModalDL.Regex.Emit
open DL Time Prog Compiler
variable {A : Type} (g : Grammar A) (f : A → D)

def data := D.pair (D.seq f g.alphabet) (D.seq (rule f) g.rules)
structure Fits (n : Nat) : Prop where
  input : (data g f).mass ≤ n
  weight : g.weight ≤ n
  width : ∀ a, (f a).mass ≤ n

def line (k n : Nat) := 1+k+k*n
def square (n : Nat) := line (n*n) (1+n+n)
def budgetR (n : Nat) := 1+line n n+(1+n+square n)

theorem budgetR_poly : Polynomial budgetR := by
  unfold budgetR square line
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

variable {g f} {n : Nat} (b : Fits g f n)
include b

theorem Fits.letters : g.alphabet.length ≤ n := by
  have := b.weight
  unfold Grammar.weight at this; omega

theorem Fits.alpha : (D.seq f g.alphabet).mass ≤ n := by
  have h := b.input
  rw [data,D.mass] at h
  omega

theorem Fits.remain {xs : List A} (k : xs.length ≤ g.alphabet.length) :
    (D.seq f xs).mass ≤ line n n :=
  D.seq_bound _ (Nat.le_trans k b.letters) (fun a _ => b.width a)

variable [DecidableEq A]

theorem Fits.matrixCost (xs) :
    (D.seq (Enc.pairOf f) (matrix g xs)).mass ≤ square n := by
  have k := List.length_filter_le (fun z : A × A => g.via xs z.1 z.2) (product g.alphabet)
  rw [product_len] at k
  exact D.seq_bound _ (Nat.le_trans k (Nat.mul_le_mul b.letters b.letters))
    (fun z _ => Nat.add_le_add (Nat.add_le_add_left (b.width z.1) _) (b.width z.2))

theorem Fits.scanCost (ys zs : List A) (h : g.alphabet.reverse = ys++zs) :
    (D.pair (.seq f zs) (tabCode g f (ys.foldl (fun l a => a::l) []))).mass ≤ budgetR n := by
  have k : zs.length ≤ g.alphabet.length := by
    have l := congrArg List.length h
    rw [List.length_reverse,List.length_append] at l
    omega
  rw [D.mass,tabCode,D.mass]
  exact Nat.add_le_add (Nat.add_le_add_left (b.remain k) _)
    (Nat.add_le_add (Nat.add_le_add_left b.alpha _) (b.matrixCost _))

def reach (x z : Prog) :=
  let xs := x.left
  (scan (reverseList xs) (both xs (startTable xs x.right)) z stepTable).right

theorem reach_eval (inj : ∀ a b, f a = f b ↔ a=b) {x} {src z : Prog}
    (e : src.run x = data g f) (m : budgetR n ≤ (z.run x).mass) :
    (reach src z).run x = D.seq (Enc.pairOf f) (matrix g g.alphabet) := by
  have a : src.left.run x = .seq f g.alphabet := by rw [run_left,e]; rfl
  have r : src.right.run x = .seq (rule f) g.rules := by rw [run_right,e]; rfl
  have init : (both src.left (startTable src.left src.right)).run x = tabCode g f [] :=
    pair_congr a (start_eval g inj a r)
  have run := scan_eval (pad:=z) (op:=fun l a => a :: l) (reverse_eval a) init
    (step_eval g inj) (fun ys zs h => Nat.le_trans (b.scanCost ys zs h) m)
  have l : g.alphabet.reverse.foldl (fun l a => a::l) [] = g.alphabet := by simp
  rw [reach,run_right,run,l]
  rfl

end ModalDL.Regex.Emit
