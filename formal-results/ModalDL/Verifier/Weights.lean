import ModalDL.Verifier.Normal

namespace ModalDL.Verifier
open DL Time Prog Certificate Graph Balance
variable {A : Type} {n : Nat} {x : D} {p q r : Prog}
  {t : Code.Sheet n} {P : Star (Class D n) Edge → Prop}

def inf := both no no
def amount (u k : Prog) := eitherTrue (eq u inf) (leq k u)

theorem amount_eval {a : Size} {k} (h : p.run x=Code.size a) (e : q.run x=.num k) :
    Yes (amount p q) x (a.has k) := by
  cases a with
  | many => exact Yes.of_yes (by simp [amount,eitherTrue,eq,inf,yes,no,h,Code.size]) trivial
  | few j =>
    exact ((equal h (show inf.run x=Code.size .many from rfl)).or (le e h)).congr
      (by simp [Code.size,Size.has])

def value (t g : Prog) := test (anyIn t (bothTrue g (eq current.right inf))) yes inf
    (sumList t (weight g (Normalize.natural current.right)))

theorem many_iff (xs : Sheet A) (P : A → Prop) : Sheet.value P xs=.many ↔
    ∃ a ∈ xs, P a.1 ∧ a.2=.many := by
  induction xs with
  | nil => simp [Sheet.value]
  | cons a xs ih =>
    by_cases h : P a.1 <;> cases k : a.2 <;>
      simp [List.mem_cons,or_and_right,exists_or,Sheet.value,h,k,← ih] <;>
      cases Sheet.value P xs <;> simp [Size.plus]

noncomputable def contributions (P : A → Prop) (a : A × Size) :=
  open Classical in
  if P a.1 then (Code.size a.2).nat else 0

theorem finite_eq (xs : Sheet A) (P : A → Prop) (h : Sheet.value P xs ≠ .many) :
    Sheet.value P xs=.few (total (contributions P) xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have k : Sheet.value P xs ≠ .many := by
      intro e
      apply h
      rw [Sheet.value,e,Size.inf]
    rw [Sheet.value,ih k,total_cons,contributions]
    split
    · rename_i e
      cases q : a.2 with
      | few => rfl
      | many => exact (h (by rw [Sheet.value,if_pos e,q,Size.inf'])).elim
    · rfl

theorem value_eval (h : p.run x=.seq Code.entry t)
    (k : ∀ j ∈ t, Yes q (.pair x (Code.entry j)) (P j.1)) :
    (value p q).run x=Code.size (Sheet.value P t) := by
  have g : Yes (anyIn p (bothTrue q (eq current.right inf))) x
      (Sheet.value P t=.many) := by
    rw [many_iff]
    apply some_ok h
    intro i e
    exact (k _ e).and (equal_as Code.size_inj rfl rfl)
  unfold Yes at g
  rw [value,run_test,show yes.run x=.num 1 from rfl]
  split
  · rename_i e
    rw [g.mp e]; rfl
  · rename_i e
    rw [finite_eq t P (mt g.mpr e)]
    apply len_sum h
    intro j hj
    have w := k _ hj
    unfold Yes at w
    rw [weight,run_test,yes,run_num,contributions]
    split
    · rename_i a
      rw [if_pos (w.mp a)]; rfl
    · rename_i a
      rw [if_neg (mt w.mpr a)]; rfl

end ModalDL.Verifier
