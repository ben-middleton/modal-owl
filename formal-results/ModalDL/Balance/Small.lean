import ModalDL.Balance.Rounding

namespace ModalDL.Balance
open DL
variable {A : Type} {xs : List A} {rs : List (Equation A)} {w u v : A → Nat}

theorem total_mono (h : ∀ a, u a ≤ v a) (xs : List A) : total u xs ≤ total v xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => simp only [total_cons]; exact Nat.add_le_add (h _) ih

theorem total_strict (h : ∀ a, u a ≤ v a) {a} (ha : a ∈ xs) (lt : u a < v a) :
    total u xs < total v xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [total_cons,total_cons]
    rcases List.mem_cons.mp ha with rfl|k
    · exact Nat.add_lt_add_of_lt_of_le lt (total_mono h xs)
    · exact Nat.add_lt_add_of_le_of_lt (h _) (ih k)

theorem reduce (ok : solves rs xs w) (a : A) (ha : a ∈ xs) (d : u a < v a)
    (l : ∀ x, u x ≤ v x) (k : ∀ x, v x ≤ w x)
    (e : ∀ r ∈ rs, sum xs u r.left + sum xs v r.right = sum xs v r.left + sum xs u r.right) :
    ∃ z, solves rs xs z ∧ total z xs < total w xs := by
  let z x := w x + u x - v x
  have eq (x : A) (_ : x ∈ xs) : z x + v x = w x + u x := by
    have := k x
    exact Nat.sub_add_cancel (by omega)
  refine ⟨z,?_,total_strict (u:=z) (fun x => by have := l x; unfold z; omega) ha
    (by have := k a; unfold z; omega)⟩
  intro r hr
  have gl := sum_eq (p:=r.left) eq
  have gr := sum_eq (p:=r.right) eq
  have := e r hr
  have := ok r hr
  unfold Equation.holds at *
  omega

theorem minimal_bound {b} (h : small rs b) (ok : solves rs xs w)
    (minimal : ∀ z, solves rs xs z → total w xs ≤ total z xs) (a) (ha : a ∈ xs) :
    w a < (2*(xs.length+b)+1)^rs.length := by
  by_cases z : w a=0
  · rw [z]; exact Nat.pow_pos (Nat.succ_pos _)
  have p : 0 < w a := Nat.pos_of_ne_zero z
  let f (i : Fin (w a+1)) (r) := score xs b r (scale w (w a) i)
  have mono (i j : Fin (w a+1)) (same : ∀ r ∈ rs, f i r=f j r) : j.val ≤ i.val := by
    apply Nat.le_of_not_lt
    intro lt
    have hi : i.val ≤ w a := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ w a := Nat.le_of_lt_succ j.isLt
    have diff : scale w (w a) i a < scale w (w a) j a := by
      rw [scale,scale,Nat.mul_div_cancel _ p,Nat.mul_div_cancel _ p]
      exact lt
    have e (r) (hr : r ∈ rs) :
        sum xs (scale w (w a) i) r.left + sum xs (scale w (w a) j) r.right =
        sum xs (scale w (w a) j) r.left + sum xs (scale w (w a) i) r.right := by
      have k := same r hr
      unfold f at k
      have := (score_eq p hi (ok r hr) (h r hr)).1
      have := (score_eq p hj (ok r hr) (h r hr)).1
      omega
    obtain ⟨u,g,m⟩ := reduce ok a ha diff (scale_mono p (Nat.le_of_lt lt)) (scale_le hj) e
    exact Nat.not_le_of_lt m (minimal u g)
  exact box rs f (fun i r hr => (score_eq p (Nat.le_of_lt_succ i.isLt)
    (ok r hr) (h r hr)).2) (fun i j e => Fin.ext
    (Nat.le_antisymm (mono j i (fun r g => (e r g).symm)) (mono i j e)))

def support (d : Nat) := 8*(d+d)*(d+d)
def bits (d b : Nat) := (2*(support d+b)+1)*d

theorem support_poly : Polynomial support :=
  .mul (.mul (.const _) (.add .var .var)) (.add .var .var)

theorem bits_poly {p q} (h : Polynomial p) (k : Polynomial q) :
    Polynomial (fun n => bits (p n) (q n)) :=
  .mul (.add (.mul (.const _) (.add (support_poly.comp h) k)) (.const 1)) h

theorem compress {b} (h : small rs b) (d : xs.Nodup) (ok : solves rs xs w) :
    ∃ ys z, ys.Sublist xs ∧ ys.length ≤ support rs.length ∧ solves rs ys z ∧
      ∀ a ∈ ys, 0 < z a ∧ z a < 2^(bits rs.length b) := by
  let rows := rs.map Equation.left ++ rs.map Equation.right
  obtain ⟨u,v,k,m,_,e⟩ := sparse rows d w
  have l : u.length ≤ support rs.length := by simpa [rows,support] using m
  have y : solves rs u v := by
    intro r hr
    rw [Equation.holds,e _ (List.mem_append_left _ (List.mem_map_of_mem hr)),
      e _ (List.mem_append_right _ (List.mem_map_of_mem hr))]
    exact ok r hr
  obtain ⟨z,g,f⟩ := minimum (solves rs u) (fun v => total v u) ⟨v,y⟩
  let kept := choose (fun a => 0<z a) u
  have sub : kept.Sublist u := List.filter_sublist
  refine ⟨kept,z,sub.trans k,Nat.le_trans sub.length_le l,?_,?_⟩
  · intro r hr
    simp only [Equation.holds,kept,sum_keep]
    exact g r hr
  · intro a ha
    have sz := minimal_bound h g f a (sub.subset ha)
    refine ⟨((mem_choose _).mp ha).2,Nat.lt_of_lt_of_le sz ?_⟩
    unfold bits
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    exact Nat.le_trans (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)

end ModalDL.Balance
