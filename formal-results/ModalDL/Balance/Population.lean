import ModalDL.Balance.Small

/-! Cardinalities with one symbol for all infinite populations. All
models and all selected subsets may be infinite. Only the reconstructed
model will need an injection into the natural numbers. -/
namespace ModalDL.Balance
open DL Classical
noncomputable section

inductive Size
  | few (n : Nat) | many
deriving DecidableEq, Repr

namespace Size

def has : Size → Nat → Prop
  | .few m,n => n ≤ m
  | .many,_ => True

def plus : Size → Size → Size
  | .few i,.few j => .few (i+j)
  | _,_ => .many

theorem ext {u v : Size} (h : ∀ k, u.has k ↔ v.has k) : u=v := by
  cases u with
  | few i =>
    cases v with
    | few j => exact congrArg few (Nat.le_antisymm ((h i).mp (Nat.le_refl _))
        ((h j).mpr (Nat.le_refl _)))
    | many => exact False.elim (Nat.not_succ_le_self _ ((h (i+1)).mpr trivial))
  | many =>
    cases v with
    | few j => exact False.elim (Nat.not_succ_le_self _ ((h (j+1)).mp trivial))
    | many => rfl

@[simp] theorem zero (a : Size) : a.plus (.few 0)=a := by cases a <;> rfl
@[simp] theorem zero' (a : Size) : (few 0).plus a=a := by cases a <;> simp [plus]
@[simp] theorem inf (a : Size) : a.plus .many=.many := by cases a <;> rfl
@[simp] theorem inf' (a : Size) : many.plus a=.many := by rfl
theorem assoc (a b c : Size) : (a.plus b).plus c=a.plus (b.plus c) := by
  cases a <;> cases b <;> cases c <;> simp [plus,Nat.add_assoc]

end Size

variable {A B : Type} {p q : A → Prop} {xs : List A}

structure Lists (xs : List A) (p : A → Prop) : Prop where
  distinct : xs.Nodup
  exact : ∀ x, x ∈ xs ↔ p x

def Wide (p : A → Prop) := ∀ k, Count k p

theorem zero_count (p : A → Prop) : Count 0 p :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem count_le {i j} (h : Count j p) (k : i ≤ j) : Count i p := by
  obtain ⟨f,g,a⟩ := h
  exact ⟨fun u => f (Fin.castLE k u),fun u => g _,fun x y e =>
    Fin.ext (congrArg (Fin.val (n:=j)) (a _ _ e))⟩

theorem nodup [DecidableEq A] (l : List A) : (distinct l).Nodup := by
  induction l with
  | nil => simp [DL.distinct]
  | cons a l ih =>
    rw [DL.distinct]
    split <;> simp_all

theorem bounded {i} (h : ¬Count i p) : ∃ xs, Lists xs p := by
  induction i with
  | zero => exact (h (zero_count _)).elim
  | succ i ih =>
    by_cases e : Count i p
    · obtain ⟨f,k,u⟩ := e
      refine ⟨distinct ((List.finRange i).map f),?_,?_⟩
      · exact nodup _
      · intro x
        simp only [mem_distinct,List.mem_map,fin_mem,true_and]
        exact ⟨fun ⟨r,e⟩ => e ▸ k r,saturated (b:=fun a => ∃ i, f i=a) h ⟨f,fun j => ⟨j,rfl⟩,u⟩
          (fun _ ⟨r,e⟩ => e ▸ k r) _⟩
    exact ih e

theorem get_inj (h : xs.Nodup) {i j} (k : xs.get i=xs.get j) : i=j := by
  have p := idx h i.isLt
  have q := idx h j.isLt
  simp only [List.get_eq_getElem] at k
  rw [k] at p
  exact Fin.ext (p.symm.trans q)

theorem Lists.count (h : Lists xs p) (k : Nat) : Count k p ↔ k ≤ xs.length := by
  constructor
  · rintro ⟨f,hf,i⟩
    exact card f xs (fun a => (h.exact _).mpr (hf a)) i
  · intro l
    exact count_le ⟨xs.get,fun i => (h.exact _).mp (xs.get_mem i),
      fun _ _ e => get_inj h.distinct e⟩ l

theorem listed_or_wide (p : A → Prop) : (∃ xs, Lists xs p) ∨ Wide p := by
  by_cases h : Wide p
  · exact .inr h
  obtain ⟨k,e⟩ := not_forall.mp h
  exact .inl (bounded e)

def size (p : A → Prop) :=
  if h : ∃ xs, Lists xs p then Size.few h.choose.length else Size.many

theorem size_spec (p : A → Prop) (k) : (size p).has k ↔ Count k p := by
  rw [size]
  split
  · rename_i h
    exact (h.choose_spec.count k).symm
  · rename_i h
    exact iff_of_true trivial ((listed_or_wide p).resolve_left h k)

theorem Lists.size_eq (h : Lists xs p) : size p=.few xs.length :=
  Size.ext fun k => (size_spec _ _).trans (h.count k)

theorem big : size p=.many ↔ Wide p := by
  constructor
  · intro e k
    rw [← size_spec,e]; trivial
  · intro h
    exact Size.ext fun k => iff_of_true ((size_spec ..).mpr (h k)) trivial

theorem finite {n} (h : size p=.few n) : ∃ xs, Lists xs p ∧ xs.length=n := by
  rcases listed_or_wide p with ⟨xs,k⟩|g
  · exact ⟨xs,k,Size.few.inj (k.size_eq.symm.trans h)⟩
  · rw [big.mpr g] at h
    contradiction

theorem infinite_mono (h : size p=.many) (e : ∀ x, p x → q x) : size q=.many :=
  big.mpr (fun k => count_mono e (big.mp h k))

theorem size_congr (h : ∀ x, p x ↔ q x) : size p=size q :=
  congrArg size (funext fun x => propext (h x))

end
end ModalDL.Balance
