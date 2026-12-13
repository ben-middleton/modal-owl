import ModalDL.Ordinary

/-! Finite control, alphabets and fixed tile sets are described by
lists covering their elements. There are no effectivity assumptions
about functions on a finite set. They are finite tables. -/
namespace ModalDL
class Finite (A : Type) : Prop where
  covered : ∃ xs : List A, ∀ x, x ∈ xs

namespace Finite
variable {A B : Type}
noncomputable def all (A : Type) [Finite A] : List A := covered.choose

@[simp] theorem mem [Finite A] (x : A) : x ∈ all A := covered.choose_spec x

theorem via [Finite A] (f : A → B) (h : ∀ y, ∃ x, f x=y) : Finite B :=
  ⟨(all A).map f,fun y => by obtain ⟨x,rfl⟩ := h y; exact List.mem_map_of_mem (mem x)⟩

instance : Finite Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
instance : Finite Unit := ⟨[()],by simp⟩
instance (k : Nat) : Finite (Fin k) := ⟨List.finRange k,DL.fin_mem⟩
instance [Finite A] : Finite (Option A) :=
  ⟨none :: (all A).map some,by intro x; cases x <;> simp⟩
instance [Finite A] [Finite B] : Finite (A × B) :=
  ⟨(all A).flatMap fun a => (all B).map (Prod.mk a),
    fun ⟨a,b⟩ => List.mem_flatMap.mpr ⟨a,mem a,List.mem_map.mpr ⟨b,mem b,rfl⟩⟩⟩
instance [Finite A] [Finite B] : Finite (A ⊕ B) :=
  ⟨(all A).map Sum.inl ++ (all B).map Sum.inr,by intro x; cases x <;> simp⟩
instance [Finite A] [Finite B] [Nonempty B] : Finite (A → B) := by
  classical
  exact ⟨tables (Classical.ofNonempty (α:=B)) (all B) (all A),complete_tables _ _ mem _ mem⟩

open Classical in
noncomputable def number [Finite A] (x : A) := (all A).idxOf x

theorem value [Finite A] (x : A) : (all A)[number x]? = some x := by
  classical
  rw [number,List.getElem?_eq_getElem (List.idxOf_lt_length (mem x))]
  exact congrArg some (DL.at_idx (mem x))

theorem inject [Finite A] {x y : A} (h : number x=number y) : x=y := by
  have e := value x
  rw [h,value] at e
  exact (Option.some.inj e).symm

open Classical in
noncomputable def collect [Finite A] (p : A → Prop) :=
  ((all A).filter fun a => decide (p a)).map number

@[simp] theorem in_table [Finite A] (p : A → Prop) (x : A) :
    number x ∈ collect p ↔ p x := by
  simp only [collect,List.mem_map,List.mem_filter,mem,true_and,decide_eq_true_eq]
  exact ⟨fun ⟨y,h,k⟩ => inject k ▸ h,fun h => ⟨x,h,rfl⟩⟩

end Finite
end ModalDL
