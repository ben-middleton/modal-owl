import ModalDL.Language

namespace ModalDL.DL

/-- A finite injection can be shortened by removing the first source
element and the target it hits. -/
theorem fin_bound {p q : Nat} (f : Fin p → Fin q) (inj : ∀ i j, f i = f j → i = j) :
    p ≤ q := by
  induction q generalizing p with
  | zero =>
    cases p with
    | zero => exact Nat.le_refl _
    | succ _ => exact Fin.elim0 (f 0)
  | succ q ih =>
    cases p with
    | zero => exact Nat.zero_le _
    | succ p =>
      let a := (f 0).val
      have avoid (i : Fin p) : (f i.succ).val ≠ a :=
        fun h => i.succ_ne_zero (inj _ _ (Fin.ext h))
      let g : Fin p → Fin q := fun i =>
        ⟨if (f i.succ).val < a then (f i.succ).val else (f i.succ).val - 1,by
          have h := avoid i
          have ha : a < q+1 := (f 0).isLt
          split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j h
      have v := congrArg Fin.val h
      have a₁ := avoid i
      have a₂ := avoid j
      apply Fin.succ_inj.mp
      apply inj
      apply Fin.ext
      dsimp only [g] at v
      split at v <;> split at v <;> omega

variable {X : Type} {k : Nat}

theorem count_range (f : Fin k → X) : ¬Count (k+1) (fun v => ∃ i, f i = v) := by
  rintro ⟨g,hg,inj⟩
  let u i := Classical.choose (hg i)
  have h (i) : f (u i) = g i := Classical.choose_spec (hg i)
  exact Nat.not_succ_le_self k (fin_bound u
    (fun i j e => inj i j ((h i).symm.trans ((congrArg f e).trans (h j)))))

/-- Any k-element subcollection of a set of size at most k exhausts
that set. The statement also covers k = 0. -/
theorem saturated {a b : X → Prop} (small : ¬Count (k+1) a) (large : Count k b)
    (sub : ∀ x, b x → a x) : ∀ x, a x → b x := by
  obtain ⟨f,hf,inj⟩ := large
  intro x hx
  apply Classical.byContradiction
  intro n
  let g : Fin (k+1) → X := Fin.cases x f
  apply small
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa [g] using sub (f i) (hf i)
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g]
    · rename_i j
      exact fun e => (n (e.symm ▸ hf j)).elim
    · rename_i i
      exact fun e => (n (e ▸ hf i)).elim
    · exact inj _ _

/-- For every positive data test fix a pool of exactly k witnesses.
This choice is needed only to expand a model. -/
noncomputable def pool {s d} (a : Row s d) (t : Test s) (v : d.Val) : Prop :=
  ∃ h : t.holds d a, ∃ i, Classical.choose h i = v

namespace pool
variable {s : Sig} {d : DataMap} (a : Row s d) (t : Test s)

theorem member (v) (h : pool a t v) : a t.prop v ∧ d.mem t.range v := by
  obtain ⟨g,i,rfl⟩ := h
  exact (Classical.choose_spec g).1 i

theorem enough (h : t.holds d a) : Count t.k (fun v => pool a t v ∧ d.mem t.range v) :=
  ⟨Classical.choose h,fun i => ⟨⟨h,i,rfl⟩,(Classical.choose_spec h).1 i |>.2⟩,
    (Classical.choose_spec h).2⟩

theorem small : ¬Count (t.k+1) (fun v => pool a t v ∧ d.mem t.range v) := by
  intro h
  obtain ⟨e,_⟩ := h.choose_spec.1 0 |>.1
  apply count_range (Classical.choose e)
  exact count_mono (fun _ h' => h'.1.choose_spec) h

end pool
end ModalDL.DL
