import ModalDL.Time.Data

/-! A prefix code on binary trees. A pair starts with a one. A number
starts with a zero, uses a two-bit code for each binary digit, and
terminates with a zero. Digits run from low to high. -/
namespace ModalDL.Time

def switch : Bool → D | false => .num 0 | true => .num 1
theorem switch_inj (a b) (e : switch a = switch b) : a = b :=
  by cases a <;> cases b <;> simp [switch] at *

namespace D

def digits (x : Nat) := (List.range (x.log2+1)).map x.testBit

def wire : List Bool → List Bool
  | [] => [false]
  | b::bs => true :: b :: wire bs

def word : D → List Bool
  | .num n => false :: wire (digits n)
  | .pair x y => true :: (word x ++ word y)

@[simp] theorem wire_length (bs) : (wire bs).length = 2*bs.length+1 := by
  induction bs <;> simp [wire, *] <;> omega

theorem word_size (x : D) : x.word.length ≤ 4*x.mass := by
  induction x <;> simp only [word,digits,mass,List.length_cons,List.length_append,
    wire_length,List.length_range,List.length_map] <;> omega

theorem digit_at (n i) : ((digits n)[i]?).getD false = n.testBit i := by
  by_cases e : i < n.log2+1
  · simp [digits,List.getElem?_eq_getElem,e]
  · have q : n < 2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [digits,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt e :
      (List.range (n.log2+1)).length ≤ i),Nat.testBit_lt_two_pow q]

theorem wire_prefix (u v r s) (e : wire u ++ r = wire v ++ s) : u=v ∧ r=s := by
  induction u generalizing v with
  | nil => cases v <;> simp [wire] at * <;> assumption
  | cons b u ih =>
    cases v with
    | nil => simp [wire] at e
    | cons c v =>
      simp only [wire,List.cons_append,List.cons.injEq,true_and] at e
      obtain ⟨rfl,h⟩ := e
      obtain ⟨rfl,rfl⟩ := ih v h
      exact ⟨rfl,rfl⟩

theorem word_prefix (x y : D) (r s) (e : x.word ++ r = y.word ++ s) : x=y ∧ r=s := by
  induction x generalizing y r s with
  | num n =>
    cases y with
    | pair => simp [word] at e
    | num m =>
      simp only [word,List.cons_append,List.cons.injEq,true_and] at e
      obtain ⟨k,rfl⟩ := wire_prefix _ _ _ _ e
      refine ⟨congrArg num (Nat.eq_of_testBit_eq ?_),rfl⟩
      intro i
      rw [← digit_at,← digit_at,k]
  | pair a b ih jh =>
    cases y with
    | num => simp [word] at e
    | pair c d =>
      simp only [word,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at e
      obtain ⟨rfl,h⟩ := ih c _ _ e
      obtain ⟨rfl,rfl⟩ := jh d _ _ h
      exact ⟨rfl,rfl⟩

theorem word_inj {x y : D} (h : x.word=y.word) : x=y :=
  (word_prefix x y [] [] (by rw [h])).1

theorem switch_mass (b) : (switch b).mass=1 := by
  cases b <;> simp [switch,mass]
  exact @Nat.log2_two_pow 0

theorem bits_mass (w) : (seq switch w).mass = 1+2*w.length := by
  induction w with
  | nil => simp [seq]
  | cons b w ih =>
    rw [seq,mass,switch_mass,ih,List.length_cons]; omega

end D
end ModalDL.Time
