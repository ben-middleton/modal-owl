import ModalDL.Verifier.Boolean

namespace ModalDL.Verifier
open DL Time Prog Balance Classical
variable {A B : Type} {x y : D} {a b c : Prog} {f : A → D} {xs : List A} {P : A → Prop}

def weight (p v : Prog) := test p yes v no
def sumList (xs g : Prog) := op .sum (map xs g)
def count (xs p : Prog) := sumList xs (weight p yes)
def anyIn (xs p : Prog) := leq yes (count xs p)
def allIn (xs p : Prog) := negate (anyIn xs (negate p))
def list (xs : Prog) := map xs current
def contains (p l : Prog) := anyIn (list l) (eq (outer p) current)
def positions (xs : Prog) := bin .range (op .length xs) xs
def atPos (xs : Prog) := bin .get current (outer xs)
def allPos (xs p : Prog) := allIn (positions xs) p

theorem len_sum {g : A → Nat} (h : a.run x=.seq f xs)
    (e : ∀ i ∈ xs, b.run (.pair x (f i))=.num (g i)) :
    (sumList a b).run x=.num (total g xs) :=
  sum_eval (map_eval _ _ _ _ _ _ h e)

theorem counted (h : a.run x=.seq f xs) (e : ∀ i ∈ xs, Yes b (.pair x (f i)) (P i)) :
    (count a b).run x=.num (takeCount xs P) := by
  let g (i) := if P i then 1 else 0
  have k : total g xs=takeCount xs P := by
    suffices ∀ l, total g l=takeCount l P from this _
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => by_cases u : P i <;> simp [g,takeCount,Balance.choose,u] at * <;> omega
  rw [← k]
  apply len_sum h
  intro i hi
  have j := e i hi
  unfold Yes at j
  by_cases u : P i <;> simp [weight,yes,no,g,j,u]

theorem one_le (xs : List A) (p : A → Prop) :
    1 ≤ takeCount xs p ↔ ∃ i ∈ xs, p i := by
  change 0 < (Balance.choose p xs).length ↔ _
  rw [List.length_pos_iff_exists_mem]
  simp only [mem_choose]

theorem some_ok (h : a.run x=.seq f xs) (e : ∀ i ∈ xs, Yes b (.pair x (f i)) (P i)) :
    Yes (anyIn a b) x (∃ i ∈ xs, P i) :=
  (le rfl (counted h e)).congr (one_le xs P)

theorem all_ok (h : a.run x=.seq f xs) (e : ∀ i ∈ xs, Yes b (.pair x (f i)) (P i)) :
    Yes (allIn a b) x (∀ i ∈ xs, P i) :=
  (some_ok h (P:=fun i => ¬P i) (fun i k => (e i k).not)).not.congr (by simp)

theorem positions_eval (h : a.run x=.seq f xs) :
    (positions a).run x=Enc.directory xs.length := by
  rw [positions,run_bin,sizeOf h,h,Time.Op.run,D.fst,D.number,D.snd,
    Nat.min_eq_left (D.seq_length ..),Enc.directory_eq]

theorem at_eval (h : a.run x=.seq f xs) (i : Fin xs.length) :
    (atPos a).run (.pair x (Enc.fin i))=f (xs.get i) :=
  get (i:=i) (out h) rfl

theorem all_pos {Q : Fin xs.length → Prop} (h : a.run x=.seq f xs)
    (e : ∀ i, Yes b (.pair x (Enc.fin i)) (Q i)) :
    Yes (allPos a b) x (∀ i, Q i) :=
  (all_ok (P:=Q) (positions_eval h) (fun i _ => e i)).congr
    ⟨fun g i => g i (fin_mem _),fun g i _ => g i⟩

theorem list_eval (h : a.run x=y) :
    (list a).run x=D.seq id y.list := by
  change D.seq (fun i => i) (a.run x).list = _
  rw [h]; rfl

theorem mem (h : a.run x=y) {v} (k : b.run x=v) :
    Yes (contains a b) x (y ∈ v.list) := by
  have t := some_ok (b:=eq (outer a) current) (list_eval k)
    (P:=fun w => y=w) (fun _ _ => equal (out h) rfl)
  exact t.congr (by simp)

end ModalDL.Verifier
