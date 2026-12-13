import ModalDL.Balance.Partition

namespace ModalDL.Balance
open DL Classical
noncomputable section

abbrev Sheet (A : Type) := List (A × Size)

namespace Sheet
variable {A : Type} {xs : List A} {p : A → Prop}

def value (p : A → Prop) : Sheet A → Size
  | [] => .few 0
  | (x,k)::ys => (if p x then k else .few 0).plus (value p ys)

def finite (xs : List A) (v : A → Nat) : Sheet A := xs.map fun a => (a,.few (v a))
def base (xs : List A) : Sheet A := finite xs (fun _ => 1)
def extra (xs : List A) : Sheet A := xs.map fun a => (a,.many)

theorem append (p : A → Prop) (l r : Sheet A) :
    value p (l++r)=(value p l).plus (value p r) := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp only [List.cons_append,value,ih,Size.assoc]

theorem finite_eq (p : A → Prop) (xs v) :
    value p (finite xs v)=.few (sum xs v p) := by
  induction xs with
  | nil => simp [finite,value]
  | cons a xs ih =>
    simp only [finite,List.map_cons,value,cons_sum] at *
    rw [ih]
    split <;> rfl

theorem base_eq (p : A → Prop) (xs) : value p (base xs)=.few (takeCount xs p) := by
  rw [base,finite_eq,units]; rfl

theorem extra_full (h : ∃ x ∈ xs, p x) : value p (extra xs)=.many := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at h
    change (if p a then Size.many else .few 0).plus (value p (extra xs)) = _
    rcases h with e|e
    · rw [if_pos e,Size.inf']
    · rw [ih e,Size.inf]

theorem extra_empty (h : ∀ x ∈ xs, ¬p x) : value p (extra xs)=.few 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if p a then Size.many else .few 0).plus (value p (extra xs)) = _
    rw [if_neg (h _ (List.mem_cons_self ..)),Size.zero',ih (fun x k => h x (List.mem_cons_of_mem _ k))]

def short (xs : Sheet A) (b : Nat) :=
  ∀ z ∈ xs, z.2.has 1 ∧ ∀ k, z.2=.few k → k<2^b

def preserves (ys : Sheet A) (xs : List A) :=
  ∀ p : A → Prop, (∀ x, p x → x ∈ xs) → value p ys=.few (takeCount xs p)

theorem retain {ys us : List A} {v} (a : ∀ y ∈ ys, y ∉ xs) (b : ∀ y ∈ us, y ∉ xs) :
    preserves (base xs ++ finite ys v ++ extra us) xs := by
  intro p h
  have e : sum ys v p=0 := by
    have u : choose p ys=[] := List.eq_nil_iff_forall_not_mem.mpr fun x k =>
      a x ((mem_choose _).mp k).1 (h x ((mem_choose _).mp k).2)
    rw [sum,u,total_nil]
  have z : ∀ y ∈ us, ¬p y := fun y k r => b y k (h y r)
  rw [append,append,base_eq,finite_eq,e,extra_empty z,Size.zero,Size.zero]

theorem preserves_counts {ys : Sheet A} (d : xs.Nodup) (k : preserves ys xs)
    (p : A → Prop) (g : ∀ x, p x → x ∈ xs) : value p ys=size p := by
  rw [k p g,← in_part d]
  exact size_congr (fun x => ⟨And.right,fun u => ⟨g _ u,u⟩⟩)

theorem baseline {ys : Sheet A} (p : A → Prop) (d : xs.Nodup) {n}
    (h : Count n (fun x => x ∈ xs ∧ p x)) : (value p (base xs ++ ys)).has n := by
  rw [append,base_eq]
  have l : n ≤ takeCount xs p := (available (in_part d p) _).mp h
  cases value p ys with
  | few => exact Nat.le_trans l (Nat.le_add_right ..)
  | many => trivial

end Sheet
end
end ModalDL.Balance
