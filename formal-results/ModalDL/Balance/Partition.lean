import ModalDL.Balance.Population

namespace ModalDL.Balance
open DL Classical
noncomputable section
variable {A B : Type} {xs ys : List A} {p q : A → Prop}

theorem plus (p q : A → Prop) (h : ∀ x, p x → q x → False) :
    size (fun x => p x ∨ q x)=(size p).plus (size q) := by
  rcases listed_or_wide p with ⟨us,u⟩|k
  · rcases listed_or_wide q with ⟨vs,v⟩|l
    · have z : Lists (us++vs) (fun x => p x ∨ q x) := by
        constructor
        · apply List.pairwise_append.mpr
          refine ⟨u.distinct,v.distinct,?_⟩
          rintro x hx y hy rfl
          exact h x ((u.exact _).mp hx) ((v.exact _).mp hy)
        · simp [u.exact,v.exact]
      rw [z.size_eq,u.size_eq,v.size_eq,List.length_append]; rfl
    · rw [big.mpr l,Size.inf]
      exact infinite_mono (big.mpr l) fun _ => Or.inr
  · rw [big.mpr k,Size.inf']
    exact infinite_mono (big.mpr k) fun _ => Or.inl

theorem one_count (p : A → Prop) : Count 1 p ↔ ∃ a, p a := by
  constructor
  · exact fun ⟨f,h,_⟩ => ⟨f 0,h 0⟩
  · exact fun ⟨a,h⟩ => ⟨fun _ => a,fun _ => h,fun i j _ => Subsingleton.elim i j⟩

theorem zero_iff (p : A → Prop) : size p=.few 0 ↔ ∀ x, ¬p x := by
  constructor
  · intro e x h
    have k := (size_spec _ _).mpr ((one_count p).mpr ⟨x,h⟩)
    rw [e] at k
    exact Nat.not_succ_le_self _ k
  · intro h
    exact (show Lists [] p from ⟨by simp,by simp [h]⟩).size_eq

theorem below (p : A → Prop) (m) (h : ¬Count m p) : ∃ k, size p=.few k ∧ k<m := by
  obtain ⟨l,g⟩ := bounded h
  exact ⟨l.length,g.size_eq,Nat.lt_of_not_ge (fun e => h ((g.count _).mpr e))⟩

theorem available {c : Size} (h : size p=c) (k) : Count k p ↔ c.has k := by
  rw [← h,size_spec]

theorem nodup_filter (p : A → Prop) (d : xs.Nodup) : (choose p xs).Nodup :=
  List.filter_sublist.nodup d

theorem units (xs : List A) (p : A → Prop) :
    sum xs (fun _ => 1) p=(choose p xs).length := by
  simp [sum,total,List.map_const',List.sum_replicate_nat]

def takeCount (xs : List A) (p : A → Prop) := (choose p xs).length

theorem take_le (xs : List A) (p : A → Prop) : takeCount xs p ≤ xs.length :=
  List.length_filter_le ..

theorem in_part (d : xs.Nodup) (p : A → Prop) :
    size (fun x => x ∈ xs ∧ p x)=.few (takeCount xs p) :=
  (show Lists (choose p xs) _ from ⟨nodup_filter p d,fun _ => mem_choose _⟩).size_eq

theorem outside (d : xs.Nodup) (p : A → Prop) :
    size p=(Size.few (takeCount xs p)).plus (size (fun x => x ∉ xs ∧ p x)) := by
  have e := plus (fun x => x ∈ xs ∧ p x) (fun x => x ∉ xs ∧ p x) (fun _ h k => k.1 h.1)
  rw [in_part d] at e
  exact (size_congr (fun x => by by_cases h : x ∈ xs <;> simp [h])).trans e

theorem wide_avoid (h : Wide p) (xs : List A) : ∃ x, x ∉ xs ∧ p x := by
  apply Classical.byContradiction
  intro g
  obtain ⟨f,u,l⟩ := h (xs.length+1)
  exact Nat.not_succ_le_self _ (card f xs (fun i =>
    Classical.byContradiction fun e => g ⟨f i,e,u i⟩) l)

theorem same_size {q : B → Prop} (f : {x // p x} → {y // q y})
    (g : {y // q y} → {x // p x}) (l : ∀ x, g (f x)=x) (r : ∀ y, f (g y)=y) :
    size p=size q := by
  have mono {X Y : Type} {s : X → Prop} {t : Y → Prop}
      (a : {x // s x} → {y // t y}) (b : {y // t y} → {x // s x})
      (e : ∀ x, b (a x)=x) {k} : Count k s → Count k t := by
    rintro ⟨v,h,u⟩
    refine ⟨fun i => (a ⟨v i,h i⟩).val,fun i => (a _).property,?_⟩
    intro i j z
    have w := congrArg b (Subtype.ext z : a ⟨v i,h i⟩=a ⟨v j,h j⟩)
    rw [e,e] at w
    exact u i j (congrArg Subtype.val w)
  exact Size.ext fun k => by
    rw [size_spec,size_spec]
    exact ⟨mono f g l,mono g f r⟩

end
end ModalDL.Balance
