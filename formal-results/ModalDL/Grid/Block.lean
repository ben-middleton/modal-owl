import ModalDL.Grid.Read

namespace ModalDL.Grid

/-- Elements of a concrete model are positions in blocks, together
with a single additional sink. -/
structure Point (a : Nat) where
  i : Nat
  j : Nat
  k : Nat
  hi : i < side a
  hj : j < side a
  hk : k ≤ a

namespace Point
variable {a : Nat}

theorem ext (p q : Point a) (h : p.i=q.i) (u : p.j=q.j) (v : p.k=q.k) : p=q := by
  cases p; cases q; simp_all

def corner (a) : Point a :=
  ⟨side a-1,side a-1,a,by have := side_pos a; omega,
    by have := side_pos a; omega,Nat.le_refl _⟩

def start (a) : Point a := ⟨0,0,0,side_pos a,side_pos a,Nat.zero_le _⟩

def run (p q : Point a) (n) := q.i=p.i ∧ q.j=p.j ∧ q.k=p.k+n

def track : Rel (Option (Point a))
  | some p, some q => run p q 1
  | some p, none => p.k=a
  | none, some _ => False
  | none, none => True

def neighbour (d) (p q : Point a) :=
  q.i=advance d false p.i ∧ q.j=advance d true p.j

def move (d : Bool) : Rel (Option (Point a))
  | some p, some q => p.k=a ∧ q.k=0 ∧ neighbour d p q
  | _, _ => False

theorem more (x : Option (Point a)) : ∃ y, track x y := by
  cases x with
  | none => exact ⟨none,trivial⟩
  | some p =>
    by_cases e : p.k=a
    · exact ⟨none,e⟩
    · have := p.hk
      exact ⟨some ⟨p.i,p.j,p.k+1,p.hi,p.hj,by omega⟩,rfl,rfl,rfl⟩

theorem follow {p : Point a} {n y} (h : Line track n (some p) y) (l : p.k+n ≤ a) :
    ∃ q, y=some q ∧ run p q n := by
  induction n generalizing p with
  | zero =>
    change some p = y at h
    exact ⟨p,h.symm,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨_|u,b,c⟩ := h
    · change p.k=a at b; omega
    · obtain ⟨i,j,k⟩ := (show run p u 1 from b)
      obtain ⟨q,rfl,i',j',k'⟩ := ih c (by omega)
      exact ⟨q,rfl,i'.trans i,j'.trans j,by omega⟩

theorem previous {q : Point a} {n x} (h : Line track n x (some q)) :
    ∃ p, x=some p ∧ run p q n := by
  induction n generalizing q with
  | zero => exact ⟨q,h,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨_|u,b,c⟩ := (line_end ..).mp h
    · contradiction
    · obtain ⟨i,j,k⟩ := (show run u q 1 from c)
      obtain ⟨p,rfl,i',j',k'⟩ := ih b
      exact ⟨p,rfl,i.trans i',j.trans j',by omega⟩

theorem arrive {p : Point a} {y} (b : p.k=0) (e : Line track a (some p) y) :
    ∃ q, y=some q ∧ q.i=p.i ∧ q.j=p.j ∧ q.k=a := by
  obtain ⟨q,h,i,j,k⟩ := follow e (by omega)
  exact ⟨q,h,i,j,by omega⟩

theorem align {d} {x y : Option (Point a)} (e : Across track (move d) a x y) :
    ∃ p q, x=some p ∧ y=some q ∧ neighbour d p q ∧ q.k=p.k := by
  obtain ⟨i,j,_|u,_|v,h,r,s,t⟩ := e <;> try contradiction
  obtain ⟨k,l,m,n⟩ := (show u.k=a ∧ v.k=0 ∧ neighbour d u v from s)
  obtain ⟨p,rfl,m₁,n₁,k₁⟩ := previous r
  obtain ⟨q,rfl,m₂,n₂,k₂⟩ := follow t (by omega)
  exact ⟨p,q,rfl,rfl,⟨by rw [m₂,m,m₁],by rw [n₂,n,n₁]⟩,by omega⟩

theorem back {p : Point a} (x y) (h : track x (some p)) (l : track y (some p)) : x=y := by
  cases x <;> cases y <;> simp only [track,run] at * <;> try contradiction
  exact congrArg some (ext _ _ (by omega) (by omega) (by omega))

theorem unique (d) (x y z : Option (Point a)) (h : move d y x) (l : move d z x) : y=z := by
  cases x <;> cases y <;> cases z <;> simp only [move,neighbour] at * <;> try contradiction
  cases d <;> simp [advance] at h l <;> apply congrArg some <;> apply ext <;> omega

end Point
end ModalDL.Grid
