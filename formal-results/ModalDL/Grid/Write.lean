import ModalDL.Grid.Block

namespace ModalDL.Grid.Tiling
open Point
variable {a : Nat} {t : Tiles} {w : List Bool} (b : Tiling t w (side a))

def mark (p : Point a) : Mark → Prop
  | .start => p.k=0
  | .finish => p.k=a
  | .sink => False
  | .origin => p.i=0 ∧ p.j=0
  | .digit d => bit (coord d p.i p.j) p.k
  | .carryIn d => carry (coord d p.i p.j) p.k
  | .tile n => b.paint p.i p.j=n
  | .west => p.i=0 ∧ p.k=0
  | .index i => p.i=i ∧ p.j=0 ∧ p.k=0
  | .input u => w[p.i]?=some u ∧ p.j=0 ∧ p.k=0
  | .blank => w.length ≤ p.i ∧ p.j=0 ∧ p.k=0

def site : Site where
  X := Option (Point a)
  anchor := some (corner a)
  edge := fun | none => Point.track | some d => Point.move d
  label := fun m x => match x with
    | none => m = .sink ∨ m = .origin
    | some p => b.mark p m

theorem begin_site : ∃ x, b.site.truth .goal x := ⟨some (start a),rfl,rfl,rfl⟩

theorem max_iff (p : Point a) (l : p.k=a) (d) :
    b.site.atEnd d (some p) ↔ coord d p.i p.j+1 = side a := by
  change bit _ p.k ∧ carry _ p.k ↔ _
  rw [l,and_comm,← carry_step]
  exact full (coord_lt p.hi p.hj d)

theorem anchored (p : Point a) (l : p.k=a) (h : b.site.atEnd false (some p))
    (g : b.site.atEnd true (some p)) : p=corner a := by
  have i : p.i+1 = side a := (b.max_iff _ l false).mp h
  have j : p.j+1 = side a := (b.max_iff _ l true).mp g
  apply ext <;> simp only [corner] <;> omega

theorem spine : b.site.Spine a := by
  refine ⟨more,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|p) h y e
    · simp [site] at h
    obtain ⟨q,rfl,_,_,k⟩ := arrive (p:=p) h e
    exact k
  · rintro (_|p) <;> simp [site,mark,Site.live]
  · rintro (_|p) h (_|q) e <;> simp [Site.track,site,mark,track,run] at *
    have := q.hk; omega
  · rintro (_|p) h (_|q) e <;> simp [Site.track,site,mark,track] at *
  · rintro (_|p) h
    · exact (h (.inl rfl)).elim
    exact back
  · rintro (_|p) h k l
    · simp [site] at h
    exact congrArg some (b.anchored p h k l)
  · rintro (_|p) h (_|q) e <;> simp [Site.track,site,mark,track,run] at *
    exact ⟨e.1.trans h.1,e.2.1.trans h.2⟩

theorem goes (d) (p : Point a) (h : p.k=a) (u : ¬b.site.atEnd d (some p)) :
    ∃ y, b.site.move d (some p) y ∧ b.site.label .start y := by
  have n := mt (b.max_iff p h d).mpr u
  have m := coord_lt p.hi p.hj d
  have i : advance d false p.i < side a := by
    cases d
    · simp [coord] at n m; simp [advance]; omega
    exact p.hi
  have j : advance d true p.j < side a := by
    cases d
    · exact p.hj
    simp [coord] at n m; simp [advance]; omega
  exact ⟨some ⟨_,_,0,i,j,Nat.zero_le _⟩,⟨h,rfl,rfl,rfl⟩,rfl⟩

theorem counter (d) : b.site.Counter a d := by
  refine ⟨?_,?_,?_,unique d,?_,?_,?_⟩
  · rintro (_|p) e
    · simp [site]
    change p.i=0 ∧ p.j=0 at e
    simp [site,mark,e.1,e.2,coord]
  · rintro (_|p) e
    · simp [site] at e
    change p.k=0 at e
    simp [site,mark,e]
  · rintro (_|p) e
    · simp [site] at e
    exact b.goes d p e
  · rintro (_|p) (_|q) e u
    · exact (u (.inl rfl)).elim
    · contradiction
    · exact (u (.inl rfl)).elim
    obtain ⟨i,j,k⟩ := (show run p q 1 from e)
    simp only [site,mark,Site.atEnd,i,j,k,carry_step,and_comm]
  · intro x y e
    obtain ⟨p,q,rfl,rfl,⟨i,j⟩,k⟩ := align (a:=a) (d:=d) e
    simp only [site,mark,i,j,k,new_coord]
    simp [advance,add_one]
  · intro x y e
    obtain ⟨p,q,rfl,rfl,⟨i,j⟩,k⟩ := align (a:=a) (d:=!d) e
    simp only [site,mark,i,j,k,new_coord]
    cases d <;> rfl

theorem geom : b.site.Shape a := ⟨b.spine,b.counter⟩

end ModalDL.Grid.Tiling
