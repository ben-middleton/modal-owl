import ModalDL.Balance.Sparse

/-! Scale a solution by k/W and round down one coefficient at a time.
For every balance equation the discrepancy of the two sides is bounded
by the support size plus the larger fixed term. -/
namespace ModalDL.Balance
open DL
variable {A : Type} {xs : List A}

structure Equation (A : Type) where
  left : A → Prop
  right : A → Prop
  a : Nat
  b : Nat

def Equation.holds (r : Equation A) (xs : List A) (w : A → Nat) :=
  sum xs w r.left + r.a = sum xs w r.right + r.b

def solves (rs : List (Equation A)) (xs : List A) (w : A → Nat) :=
  ∀ r ∈ rs, r.holds xs w

def small (rs : List (Equation A)) (b : Nat) :=
  ∀ r ∈ rs, r.a ≤ b ∧ r.b ≤ b

def scale (w : A → Nat) (W k : Nat) (x : A) := k*w x/W

variable {W i j b : Nat} {w : A → Nat}

theorem scale_le (h : i ≤ W) (x : A) : scale w W i x ≤ w x :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

theorem scale_mono (g : 0 < W) (h : i ≤ j) (x : A) : scale w W i x ≤ scale w W j x :=
  (Nat.le_div_iff_mul_le g).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mul_le_mul_right _ h))

theorem rounded (xs : List A) (w : A → Nat) (g : 0 < W) (i) :
    W*total (scale w W i) xs ≤ i*total w xs ∧
    i*total w xs ≤ W*(total (scale w W i) xs + xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have lo : W*scale w W i x ≤ i*w x := Nat.mul_div_le ..
    have up : i*w x < W*scale w W i x + W := by
      have := Nat.mod_add_div (i*w x) W
      have := Nat.mod_lt (i*w x) g
      unfold scale; omega
    simp only [total_cons,Nat.mul_add,List.length_cons,Nat.mul_one] at ih ⊢
    omega

theorem discrepancy {p q : A → Prop} (g : 0 < W) (h : i ≤ W)
    (e : sum xs w p ≤ sum xs w q + b) :
    sum xs (scale w W i) p ≤ sum xs (scale w W i) q + (xs.length+b) := by
  have low := (rounded (choose p xs) w g i).1
  have high := (rounded (choose q xs) w g i).2
  have l : (choose q xs).length ≤ xs.length := List.length_filter_le ..
  have h₁ := Nat.mul_le_mul_left i e
  have h₂ := Nat.mul_le_mul_right b h
  have h₃ := Nat.mul_le_mul_left W l
  apply Nat.le_of_mul_le_mul_left _ g
  simp only [sum,Nat.mul_add] at h₁ high ⊢
  omega

noncomputable def score (xs : List A) (b : Nat) (r : Equation A) (v : A → Nat) :=
  sum xs v r.left + (xs.length+b) - sum xs v r.right

theorem score_eq {r : Equation A} (g : 0 < W) (h : i ≤ W)
    (e : r.holds xs w) (l : r.a ≤ b ∧ r.b ≤ b) :
    let v := scale w W i
    score xs b r v + sum xs v r.right = sum xs v r.left + (xs.length+b) ∧
    score xs b r v < 2*(xs.length+b)+1 := by
  unfold Equation.holds at e
  have u := discrepancy (w:=w) (xs:=xs) (p:=r.left) (q:=r.right) (b:=b) g h (by omega)
  have k := discrepancy (w:=w) (xs:=xs) (p:=r.right) (q:=r.left) (b:=b) g h (by omega)
  dsimp [score]
  omega

end ModalDL.Balance
