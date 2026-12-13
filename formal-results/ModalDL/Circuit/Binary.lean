import ModalDL.Circuit.Word

/-! Little-endian numbers with the empty string for zero. This internal
representation differs from the prefix code only at zero. -/
namespace ModalDL.Circuit
open Time

def bin (n : Nat) : Word := if n=0 then [] else D.digits n
def low (n : Nat) := decide (n%2=1)
def val (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem bin_zero : bin 0 = [] := by simp [bin]
theorem width (n) (h : n≠0) : (bin n).length=n.log2+1 := by simp [bin,h,D.digits]
theorem small (n) : (bin n).length ≤ n.log2+1 := by simp [bin,D.digits]; split <;> simp
theorem log_le (n) : n.log2 ≤ (bin n).length := by
  by_cases h : n=0
  · simp [h]
  rw [width _ h]; omega

theorem upper (n) : n < 2^(bin n).length := by
  by_cases h : n=0
  · simp [h]
  rw [width _ h]; exact Nat.lt_log2_self

theorem lower_bound {n k} (h : n < 2^k) : (bin n).length ≤ k := by
  by_cases e : n=0
  · simp [e]
  rw [width _ e]; exact (Nat.log2_lt e).mpr h

theorem bin_mono {a b : Nat} (h : a ≤ b) : (bin a).length ≤ (bin b).length :=
  lower_bound (Nat.lt_of_le_of_lt h (upper b))

theorem bin_add (a b) : (bin (a+b)).length ≤ (bin a).length+(bin b).length+2 := by
  have := D.log_sum a b
  have := log_le a
  have := log_le b
  have := small (a+b)
  omega

theorem bin_mul (a b) : (bin (a*b)).length ≤ (bin a).length+(bin b).length+2 := by
  have := D.log_product a b
  have := log_le a
  have := log_le b
  have := small (a*b)
  omega

@[simp] theorem isEmpty_bin (n) : (bin n).isEmpty=decide (n=0) := by
  by_cases h : n=0
  · simp [h]
  have p : bin n≠[] := fun g => by have l := width n h; rw [g] at l; simp at l
  simp [h,p]

theorem digit (n i : Nat) : ((bin n)[i]?).getD false=n.testBit i := by
  by_cases h : n=0
  · simp [h]
  rw [bin,if_neg h,D.digit_at]

theorem bin_inj (x y : Nat) : bin x=bin y ↔ x=y := by
  refine ⟨fun h => Nat.eq_of_testBit_eq ?_,congrArg _⟩
  intro i; rw [← digit,← digit,h]

@[simp] theorem head_bin (n) : (bin n).head?.getD false=low n := by
  rw [List.head?_eq_getElem?,digit,Nat.testBit_zero]; rfl

theorem half_length {n} (h : n≠0) : (bin n).length=(bin (n/2)).length+1 := by
  have u := upper n
  have v := upper (n/2)
  have l : n<2^((bin (n/2)).length+1) := by rw [Nat.pow_succ]; omega
  have e := lower_bound l
  have z := width n h
  rw [z,Nat.pow_succ] at u
  have := lower_bound (show n/2 < 2^n.log2 by omega)
  omega

@[simp] theorem tail_bin (n) : (bin n).tail=bin (n/2) := by
  by_cases h : n=0
  · simp [h]
  have len := half_length h
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  have e := digit n (i+1)
  have k := digit (n/2) i
  rw [List.getElem?_eq_getElem (by omega),Nat.testBit_succ,← k,
    List.getElem?_eq_getElem hj] at e
  rw [List.getElem_tail]; exact e

theorem bin_cons {n} (h : n≠0) : bin n=low n::bin (n/2) := by
  rw [← tail_bin,← head_bin]
  have := half_length h
  cases p : bin n <;> simp_all

@[simp] theorem norm (n : Nat) : val (low n)=n%2 := by
  unfold val low; split <;> simp_all <;> omega

theorem shifted (n : Nat) (u : Bool) :
    bin (2*n+val u) = (if n=0 ∧ u=false then [] else u::bin n) := by
  by_cases k : n=0 ∧ u=false
  · obtain ⟨rfl,rfl⟩ := k; rfl
  have h : 2*n+val u≠0 := by cases u <;> simp [val] at * <;> omega
  have e : low (2*n+val u)=u := by cases u <;> simp [low,val]
  have j : (2*n+val u)/2=n := by cases u <;> simp [val] <;> omega
  rw [bin_cons h,if_neg k,e,j]

theorem dbl_length (n) : (bin (2*n)).length ≤ (bin n).length+1 := by
  apply lower_bound
  rw [Nat.pow_succ]
  have := upper n
  omega

variable {I : Type} {x : I → Word} {a b : I → Nat}

namespace Fast

theorem zero (g : Fast x (fun i => bin (a i))) : Fast x (signal (fun i => decide (a i=0))) := by
  exact g.isCons.not.congr (fun i => by simp [signal])

theorem lowBit (g : Fast x (fun i => bin (a i))) : Fast x (signal (fun i => low (a i))) :=
  g.head.congr (by simp [signal])

theorem half (g : Fast x (fun i => bin (a i))) : Fast x (fun i => bin (a i/2)) :=
  g.tail.congr (by simp)

theorem double (g : Fast x (fun i => bin (a i))) : Fast x (fun i => bin (2*a i)) := by
  apply (g.zero.cond (const _ []) (g.cons false)).congr
  intro i
  have k := shifted (a i) false
  simpa [val] using k.symm

theorem eqNat (g : Fast x (fun i => bin (a i))) (h : Fast x (fun i => bin (b i))) :
    Fast x (signal (fun i => decide (a i=b i))) := by
  apply (g.eq h).congr
  intro i
  simp only [signal,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp [bin_inj]

end Fast
end ModalDL.Circuit
