import Std

/-! A local construction common to EL and DL. Pull relations back along
this retraction to interpret unused identity slots. Select a named default
whenever any named object is present, so shared key witnesses project too. -/
namespace ModalOWL
variable {X : Type}

structure Retraction (live named : X → Prop) where
  toFun : X → X
  fix : ∀ x, live x → toFun x = x
  into : (∃ y, live y) → ∀ x, live (toFun x)
  preserves : (∃ y, live y ∧ named y) → ∀ x, named x → named (toFun x)

noncomputable def retract (live named : X → Prop) : Retraction live named := by
  classical
  let p (x : X) := if live x then x else
    if h : ∃ y, live y ∧ named y then Classical.choose h else
    if h : ∃ y, live y then Classical.choose h else x
  refine ⟨p,fun x hx => by simp [p,hx],?_,?_⟩
  · intro h x
    by_cases hx : live x
    · simp [p,hx]
    by_cases hn : ∃ y, live y ∧ named y
    · simpa [p,hx,hn] using (Classical.choose_spec hn).1
    · simpa [p,hx,hn,h] using Classical.choose_spec h
  · intro h x hn
    by_cases hx : live x
    · simpa [p,hx] using hn
    · simpa [p,hx,h] using (Classical.choose_spec h).2

end ModalOWL
