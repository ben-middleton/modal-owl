import ModalDL.Grid.Carry

namespace ModalDL.Grid
abbrev Step := Option Bool
variable {X : Type}
abbrev Rel (X : Type) := X → X → Prop

/-- A path of exactly `n` internal steps. -/
def Line (e : Rel X) : Nat → Rel X
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, e x z ∧ Line e n z y

theorem line_add {e : Rel X} (n m : Nat) (x y : X) :
    Line e (n+m) x y ↔ ∃ z, Line e n x z ∧ Line e m z y := by
  induction n generalizing x with
  | zero => simp [Line]
  | succ n ih =>
    simp only [Nat.succ_add,Line,ih]
    constructor
    · rintro ⟨u,a,v,b,c⟩
      exact ⟨v,⟨u,a,b⟩,c⟩
    · rintro ⟨v,⟨u,a,b⟩,c⟩
      exact ⟨u,a,v,b,c⟩

theorem line_end {e : Rel X} (n : Nat) (x y : X) :
    Line e (n+1) x y ↔ ∃ z, Line e n x z ∧ e z y := by
  rw [line_add n 1]
  simp [Line]

/-- A path with exactly one neighbouring-block step and `n` internal
steps, in any order. -/
def Across (e f : Rel X) (n : Nat) (x y : X) :=
  ∃ i j u v, i+j=n ∧ Line e i x u ∧ f u v ∧ Line e j v y

theorem across_zero (e f : Rel X) (x y) : Across e f 0 x y ↔ f x y := by
  constructor
  · rintro ⟨i,j,u,v,h,p,q,r⟩
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    change x = u at p
    change v = y at r
    exact p.symm ▸ r ▸ q
  · exact fun h => ⟨0,0,x,y,rfl,rfl,h,rfl⟩

theorem across_add (e f : Rel X) (n m : Nat) (x y : X) :
    Across e f (n+m) x y ↔ (∃ z, Line e n x z ∧ Across e f m z y) ∨
      (∃ z, Across e f n x z ∧ Line e m z y) := by
  constructor
  · rintro ⟨i,j,u,v,h,p,q,r⟩
    by_cases g : n ≤ i
    · rw [show i=n+(i-n) by omega,line_add] at p
      obtain ⟨z,a,b⟩ := p
      exact .inl ⟨z,a,i-n,j,u,v,by omega,b,q,r⟩
    · rw [show j=n-i+m by omega,line_add] at r
      obtain ⟨z,a,b⟩ := r
      exact .inr ⟨z,⟨i,n-i,u,v,by omega,p,q,a⟩,b⟩
  · rintro (⟨z,a,i,j,u,v,h,p,q,r⟩|⟨z,⟨i,j,u,v,h,p,q,r⟩,a⟩)
    · exact ⟨n+i,j,u,v,by omega,(line_add ..).mpr ⟨z,a,p⟩,q,r⟩
    · exact ⟨i,j+m,u,v,by omega,p,q,(line_add ..).mpr ⟨z,r,a⟩⟩

end ModalDL.Grid
