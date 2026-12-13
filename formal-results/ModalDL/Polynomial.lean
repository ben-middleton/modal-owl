import ModalDL.Size

/-! Monotone polynomials with natural coefficients, used to state
uniform resource bounds on indexed inputs. -/
namespace ModalDL

inductive Polynomial : (Nat → Nat) → Prop
  | var : Polynomial id
  | const (n : Nat) : Polynomial (fun _ => n)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun x => f x + g x)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun x => f x * g x)

namespace Polynomial
variable {f g : Nat → Nat}

theorem comp (h : Polynomial f) (k : Polynomial g) : Polynomial (fun x => f (g x)) := by
  induction h with
  | var => exact k
  | const n => exact .const n
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem mono (h : Polynomial f) {a b} (e : a ≤ b) : f a ≤ f b := by
  induction h with
  | var => exact e
  | const => exact Nat.le_refl _
  | add _ _ l r => exact Nat.add_le_add l r
  | mul _ _ l r => exact Nat.mul_le_mul l r

theorem power (h : Polynomial f) (k : Nat) : Polynomial (fun x => (f x)^k) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; exact .const _
  | succ k ih => simp only [Nat.pow_succ]; exact ih.mul h

end Polynomial

namespace DL
variable {X Y : Type} {k n : Nat}

theorem total_flatMap (v : Y → Nat) (f : X → List Y) (xs) :
    total v (xs.flatMap f) = total (fun x => total v (f x)) xs := by
  induction xs <;> simp [*]

theorem list_bound {w : X → Nat} {xs : List X} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, w x ≤ k) : total w xs ≤ n * k :=
  Nat.le_trans (total_bound w h) (Nat.mul_le_mul_right _ l)

theorem map_bound {v : Y → Nat} {xs : List X} {f : X → Y} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, v (f x) ≤ k) : total v (xs.map f) ≤ n * k := by
  rw [total_map]
  exact list_bound l h

theorem loop_bound {v : Y → Nat} {xs : List X} {f : X → List Y} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, total v (f x) ≤ k) : total v (xs.flatMap f) ≤ n * k := by
  rw [total_flatMap]
  exact list_bound l h

theorem succ_log (k : Nat) : (k+1).log2 ≤ k.log2+1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by omega),Nat.pow_succ]
  have := Nat.lt_log2_self (n:=k)
  omega

theorem flatPoly : Polynomial (fun n => 2*n + n*(2*n)) :=
  .add (.mul (.const _) .var) (.mul .var (.mul (.const _) .var))

end DL
end ModalDL
