import ModalDL.Certificate.Abridge

/-! Building blocks for checking untrusted certificates. Every test
below is a program in the same polynomial time algebra as the reductions.
An arbitrary non-one result denotes failure. -/
namespace ModalDL.Verifier
open DL Time Prog
variable {A : Type} {x y z : D} {a b c d : Prog} {P Q R : Prop}

def Yes (a : Prog) (x : D) (P : Prop) := a.run x=.num 1 ↔ P
def yes := num 1
def no := num 0
def eq (p q : Prog) := test p q yes no
def bothTrue (p q : Prog) := test p yes q no
def eitherTrue (p q : Prog) := test p yes yes q
def implies (p q : Prog) := test p yes q yes
def negate (p : Prog) := test p yes no yes
def same (p q : Prog) := test p yes q (negate q)
def leq (p q : Prog) := bin .le p q

theorem accept : Yes yes x True := iff_true_intro rfl
theorem reject : Yes no x False := iff_false_intro (by simp [no])

theorem Yes.congr (h : Yes a x P) (k : P ↔ Q) : Yes a x Q := Iff.trans h k
theorem Yes.of_yes (e : a.run x=.num 1) (k : P) : Yes a x P := iff_of_true e k
theorem Yes.of_no (e : a.run x≠.num 1) (k : ¬P) : Yes a x P := iff_of_false e k

theorem equal (u : a.run x=y) (v : b.run x=z) : Yes (eq a b) x (y=z) := by
  simp [Yes,eq,u,v,yes,no]

theorem equal_as {f : A → D} {i j} (e : ∀ i j, f i=f j ↔ i=j)
    (u : a.run x=f i) (v : b.run x=f j) : Yes (eq a b) x (i=j) :=
  (equal u v).congr (e _ _)

theorem isTrue {b : Bool} (h : a.run x=switch b) : Yes a x (b=true) := by
  cases b <;> simp [Yes,h,switch]

theorem Yes.and (h : Yes a x P) (k : Yes b x Q) : Yes (bothTrue a b) x (P ∧ Q) := by
  unfold Yes at *
  by_cases e : P <;> simp [bothTrue,yes,no,h,k,e]

theorem Yes.or (h : Yes a x P) (k : Yes b x Q) : Yes (eitherTrue a b) x (P ∨ Q) := by
  unfold Yes at *
  by_cases e : P <;> simp [eitherTrue,yes,no,h,k,e]

theorem Yes.imp (h : Yes a x P) (k : Yes b x Q) : Yes (implies a b) x (P → Q) := by
  unfold Yes at *
  by_cases e : P <;> simp [implies,yes,h,k,e]

theorem Yes.not (h : Yes a x P) : Yes (negate a) x (¬P) := by
  unfold Yes at *
  by_cases e : P <;> simp [negate,yes,no,h,e]

theorem Yes.iff (h : Yes a x P) (k : Yes b x Q) : Yes (same a b) x (P ↔ Q) := by
  have n := k.not
  unfold Yes at *
  by_cases e : P <;> simp [same,yes,h,k,e,n]

theorem le {i j : Nat} (h : a.run x=.num i) (k : b.run x=.num j) : Yes (leq a b) x (i≤j) := by
  simp [Yes,leq,Time.Op.run,h,k]

theorem Yes.branch (h : Yes a x P) (k : P → Yes b x Q) (l : ¬P → Yes c x Q) :
    Yes (test a yes b c) x Q := by
  unfold Yes at *
  rw [run_test,yes,run_num]
  split
  · exact k (h.mp (by assumption))
  · exact l (mt h.mpr (by assumption))

theorem Yes.after (h : Yes a y P) (k : b.run x=y) : Yes (Prog.after a b) x P := by
  rw [Yes,run_after,k]; exact h

theorem Yes.outer (h : Yes a x P) (z : D) : Yes (Prog.outer a) (.pair x z) P := h
theorem out (h : a.run x=y) {u : D} : (outer a).run (.pair x u)=y := h

theorem fst (h : a.run x=.pair y z) : a.left.run x=y := by rw [run_left,h]; rfl
theorem snd (h : a.run x=.pair y z) : a.right.run x=z := by rw [run_right,h]; rfl

theorem sizeOf {f : A → D} {xs} (h : a.run x=.seq f xs) :
    (op .length a).run x=.num xs.length := by rw [run_op,h,seq_len]

theorem get {f : A → D} {xs : List A} {i : Fin xs.length}
    (h : a.run x=.seq f xs) (k : b.run x=.num i) :
    (bin .get b a).run x = f (xs.get i) := by rw [run_bin,h,k,seq_get]

theorem sum_eval {f : A → Nat} {xs : List A} (h : a.run x=.seq (fun i => .num (f i)) xs) :
    (op .sum a).run x = .num (total f xs) := by
  rw [run_op,h,Time.Op.run,D.list_seq,total_map]
  rfl

end ModalDL.Verifier
