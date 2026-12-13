import ModalDL.Balance.Reserve

namespace ModalDL.Balance
open DL Classical
noncomputable section
variable {A : Type}

abbrev Match (A : Type) := (A → Prop) × (A → Prop)

namespace Ledger

def tests (rs : List (Match A)) := rs.map Prod.fst ++ rs.map Prod.snd
def finiteSide (r : Match A) := ¬Wide r.1
def equation (b : List A) (r : Match A) : Equation A :=
  ⟨r.1,r.2,takeCount b r.1,takeCount b r.2⟩
def equations (b : List A) (rs : List (Match A)) :=
  (choose finiteSide rs).map (equation b)

def correct (rs : List (Match A)) := ∀ r ∈ rs, size r.1=size r.2

variable {b : List A} {rs : List (Match A)}

theorem mem {r} (hr : r ∈ rs) : r.1 ∈ tests rs ∧ r.2 ∈ tests rs :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hr),List.mem_append_right _ (List.mem_map_of_mem hr)⟩

theorem length (b : List A) (rs : List (Match A)) :
    (equations b rs).length ≤ rs.length := by
  rw [equations,List.length_map]; exact List.length_filter_le ..

theorem constants (b : List A) (rs : List (Match A)) : small (equations b rs) b.length := by
  intro r hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨take_le ..,take_le ..⟩

theorem opposite (h : correct rs) {r} (e : r ∈ rs) : Wide r.1 ↔ Wide r.2 := by
  rw [← big,← big,h r e]

theorem solution (d : b.Nodup) (h : correct rs) :
    solves (equations b rs) (stock b (tests rs)) (fun _ => 1) := by
  intro row u
  obtain ⟨r,v,rfl⟩ := List.mem_map.mp u
  obtain ⟨e,k⟩ := (mem_choose _).mp v
  have q := (not_congr (opposite h e)).mp k
  have p := h r e
  rw [count_stock b _ d _ (mem e).1 k,count_stock b _ d _ (mem e).2 q] at p
  rw [Equation.holds,units,units]
  exact Size.few.inj p

theorem balances (h : correct rs) {ys : List A} {w} (ok : solves (equations b rs) ys w)
    (r) (e : r ∈ rs) :
    let sheet := Sheet.base b ++ (Sheet.finite ys w ++ Sheet.extra (rest b (tests rs)))
    Sheet.value r.1 sheet = Sheet.value r.2 sheet := by
  simp only [Sheet.append,Sheet.base_eq,Sheet.finite_eq]
  obtain ⟨u,v⟩ := mem e
  by_cases g : Wide r.1
  · simp only [rest_infinite b _ _ u g,rest_infinite b _ _ v ((opposite h e).mp g),Size.inf]
  · rw [rest_finite b _ _ u g,rest_finite b _ _ v ((not_congr (opposite h e)).mp g),Size.zero,Size.zero]
    have z := ok _ (List.mem_map.mpr ⟨r,(mem_choose _).mpr ⟨e,g⟩,rfl⟩)
    simp only [Equation.holds,equation] at z
    simp only [Size.plus,Nat.add_comm (takeCount b _),z]

def lengthBound (d k : Nat) := k + support d + (d+d)
def bitBound (d k : Nat) := bits d k + 1

theorem length_poly {p q} (u : Polynomial p) (v : Polynomial q) :
    Polynomial (fun n => lengthBound (p n) (q n)) :=
  .add (v.add (support_poly.comp u)) (u.add u)
theorem bit_poly {p q} (u : Polynomial p) (v : Polynomial q) :
    Polynomial (fun n => bitBound (p n) (q n)) := (bits_poly u v).add (.const _)

/-- Compression over an arbitrary domain. Equal counts remain equal.
Each designated point is retained once and no new copy of it is made. -/
theorem compress (d : b.Nodup) (h : correct rs) :
    ∃ tail : Sheet A,
      let v := Sheet.base b ++ tail
      v.length ≤ lengthBound rs.length b.length ∧
      Sheet.short v (bitBound rs.length b.length) ∧ Sheet.preserves v b ∧
      ∀ r ∈ rs, Sheet.value r.1 v=Sheet.value r.2 v := by
  obtain ⟨ys,z,k,l,e,t⟩ := Balance.compress (constants b rs) (nodup _) (solution d h)
  have small := support_poly.mono (length b rs)
  have cap : bits (equations b rs).length b.length ≤ bitBound rs.length b.length :=
    Nat.le_succ_of_le ((bits_poly Polynomial.var (.const b.length)).mono (length b rs))
  have len : (rest b (tests rs)).length ≤ rs.length+rs.length := by
    simpa [tests] using rest_len b (tests rs)
  refine ⟨Sheet.finite ys z ++ Sheet.extra (rest b (tests rs)),?_,?_,?_,balances h e⟩
  · simp only [Sheet.base,Sheet.extra,Sheet.finite,List.length_append,List.length_map,lengthBound]
    omega
  · intro a g
    simp only [Sheet.base,Sheet.extra,Sheet.finite,List.mem_append,List.mem_map] at g
    rcases g with ⟨x,_,rfl⟩|⟨x,u,rfl⟩|⟨x,_,rfl⟩
    · simp [Size.has,bitBound]
    · obtain ⟨p,q⟩ := t x u
      exact ⟨p,fun _ eq => Size.few.inj eq ▸ Nat.lt_of_lt_of_le q
        (Nat.pow_le_pow_right (by decide) cap)⟩
    · simp [Size.has]
  · rw [← List.append_assoc]
    exact Sheet.retain (fun _ g => clean _ _ _ (k.subset g)) (fun _ g => (rest_clean _ _ g).1)

end Ledger
end
end ModalDL.Balance
