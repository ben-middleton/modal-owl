import ModalDL.Grid.Square

/-! The binary digits of one coordinate occupy successive positions
along a block. The incoming carry at position zero is always set. -/
namespace ModalDL.Grid

def bit (x i : Nat) := x.testBit i = true
def carry (x i : Nat) := ∀ k, k < i → bit x k
def flip (p q : Prop) := (p ↔ ¬q)
def side (a : Nat) := 2^(a+1)

theorem side_pos (a) : 0 < side a := Nat.two_pow_pos _

@[simp] theorem bit_zero (i) : ¬bit 0 i := by simp [bit]

@[simp] theorem carry_zero (x) : carry x 0 := by simp [carry]

theorem carry_step (x i) : carry x (i+1) ↔ carry x i ∧ bit x i := by
  refine ⟨fun h => ⟨fun k e => h k (by omega),h i (by omega)⟩,?_⟩
  rintro ⟨h,g⟩ k e
  by_cases z : k=i
  · exact z.symm ▸ g
  exact h k (by omega)

theorem carry_shift (x i) : carry x (i+1) ↔ x%2=1 ∧ carry (x/2) i := by
  constructor
  · intro h
    exact ⟨by simpa [bit,Nat.testBit_zero] using h 0 (by omega),
      fun k e => by simpa [bit,Nat.testBit_succ] using h (k+1) (by omega)⟩
  · rintro ⟨h,g⟩ (_|k) e
    · simp [bit,Nat.testBit_zero,h]
    simpa only [bit,Nat.testBit_succ] using g k (by omega)

theorem add_one (x i) : bit (x+1) i ↔ flip (bit x i) (carry x i) := by
  induction i generalizing x with
  | zero =>
    simp [flip,bit,Nat.testBit_zero]
    omega
  | succ i ih =>
    rw [carry_shift]
    by_cases h : x%2=1
    · simpa [bit,Nat.testBit_succ,flip,h,show (x+1)/2=x/2+1 by omega] using ih (x/2)
    · simp [bit,Nat.testBit_succ,flip,h,show (x+1)/2=x/2 by omega]

theorem full {x k} (h : x < 2^k) : carry x k ↔ x+1 = 2^k := by
  have eq : carry x k ↔ x = 2^k-1 := by
    constructor
    · intro g
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow_sub_one]
      by_cases e : i < k
      · simpa [bit,e] using g i e
      · have lim : x < 2^i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow lim,e]
    · intro e i hi
      simp [e,bit,Nat.testBit_two_pow_sub_one,hi]
  rw [eq]; omega

theorem coord_lt {i j a} (hi : i < side a) (hj : j < side a) (d) :
    coord d i j < side a := by cases d <;> assumption

theorem new_coord (i j : Nat) (d a : Bool) :
    coord a (advance d false i) (advance d true j) =
      advance d a (coord a i j) := by cases a <;> rfl

end ModalDL.Grid
