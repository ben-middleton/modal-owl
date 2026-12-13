import ModalDL.Balance.Ledger

namespace ModalDL.Balance
open DL Classical
noncomputable section

def Index : Size → Type
  | .few n => Fin n
  | .many => Nat

def slot : (s : Size) → Index s → Nat
  | .few _,v => Fin.val v
  | .many,v => v

theorem slot_inj (s x y) (e : slot s x=slot s y) : x=y := by
  cases s with
  | few => exact Fin.ext e
  | many => exact e

theorem index_size (s : Size) : size (fun _ : Index s => True)=s := by
  cases s with
  | few n =>
    apply Size.ext
    intro k
    rw [size_spec]
    exact ⟨fun ⟨f,_,a⟩ => fin_bound f a,fun h => count_le (p:=fun _ : Fin n => True)
      ⟨id,fun _ => trivial,fun _ _ e => e⟩ h⟩
  | many =>
    exact big.mpr fun _ => ⟨Fin.val,fun _ => trivial,fun _ _ e => Fin.ext e⟩

theorem split_size {A B : Type} (u : A → Prop) (v : B → Prop) :
    size (Sum.elim u v)=(size u).plus (size v) := by
  let l : A ⊕ B → Prop := Sum.elim u (fun _ => False)
  let r : A ⊕ B → Prop := Sum.elim (fun _ => False) v
  have d : ∀ x, l x → r x → False := by rintro (a|b) <;> simp [l,r]
  have k : size (Sum.elim u v)=size (fun x => l x ∨ r x) :=
    size_congr (by rintro (a|b) <;> simp [l,r])
  have a : size u=size l := by
    let f : {x // u x} → {x // l x} := fun x => ⟨.inl x.val,x.property⟩
    let g : {x // l x} → {x // u x}
      | ⟨.inl x,h⟩ => ⟨x,h⟩
      | ⟨.inr _,h⟩ => False.elim h
    apply same_size f g (fun _ => rfl)
    rintro ⟨x|y,h⟩
    · rfl
    · exact False.elim h
  have b : size v=size r := by
    let f : {x // v x} → {x // r x} := fun x => ⟨.inr x.val,x.property⟩
    let g : {x // r x} → {x // v x}
      | ⟨.inr x,h⟩ => ⟨x,h⟩
      | ⟨.inl _,h⟩ => False.elim h
    apply same_size f g (fun _ => rfl)
    rintro ⟨x|y,h⟩
    · exact False.elim h
    · rfl
  rw [k,plus _ _ d,a,b]

namespace Sheet
variable {A B : Type}

def Place : Sheet A → Type
  | [] => Empty
  | (_,n)::v => Index n ⊕ Place v

def entry : (v : Sheet A) → Place v → A
  | [],x => Empty.elim x
  | (a,_)::v,x => Sum.elim (fun _ => a) (entry v) x

def key : (v : Sheet A) → Place v → Nat
  | [],x => Empty.elim x
  | (_,n)::v,x => Sum.elim (fun i => 2*slot n i) (fun i => 2*key v i+1) x

theorem entry_mem (v : Sheet A) (x : v.Place) : ∃ s, (v.entry x,s) ∈ v := by
  induction v with
  | nil => exact Empty.elim x
  | cons a v ih =>
    rcases a with ⟨b,n⟩
    change Index n ⊕ Place v at x
    cases x with
    | inl i => exact ⟨n,List.mem_cons_self ..⟩
    | inr i =>
      obtain ⟨s,h⟩ := ih i
      exact ⟨s,List.mem_cons_of_mem _ h⟩

theorem key_inj (v : Sheet A) (x y) (e : v.key x=v.key y) : x=y := by
  induction v with
  | nil => exact Empty.elim x
  | cons a v ih =>
    rcases a with ⟨b,n⟩
    change Index n ⊕ Place v at x y
    cases x <;> cases y <;> simp only [key,Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (slot_inj n _ _ (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (ih _ _ (by omega))

theorem value_eq (p : A → Prop) (v : Sheet A) :
    size (fun i => p (entry v i))=value p v := by
  induction v with
  | nil => exact (zero_iff _).mpr (fun i => Empty.elim i)
  | cons a v ih =>
    rcases a with ⟨b,n⟩
    have q : (fun i => p (entry ((b,n)::v) i)) =
        Sum.elim (fun _ : Index n => p b) (fun i => p (entry v i)) := by
      funext x
      change Index n ⊕ Place v at x
      cases x <;> rfl
    rw [q,split_size,ih,value]
    by_cases h : p b
    · simp only [h,↓reduceIte,index_size]
    · rw [(zero_iff _).mpr (fun _ => h),if_neg h]

def convert (v : Sheet A) (f : A → B) : Sheet B := v.map fun t => (f t.1,t.2)

theorem convert_eq (v : Sheet A) (f : A → B) (p : B → Prop) :
    value p (v.convert f)=value (fun x => p (f x)) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [convert,List.map_cons,value] at *
    rw [ih]

end Sheet
end
end ModalDL.Balance
