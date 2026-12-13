import ModalDL.Grid.Expansion

namespace ModalDL.Grid.Code
open DL Lower Time
variable {n : Nat} {X : Type}

def splits (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).flatMap fun i => (List.range (n+1)).flatMap fun j =>
    if i+j=n then [(i,j)] else []

theorem split_iff (i j n) : (i,j) ∈ splits n ↔ i+j=n := by
  simp only [splits,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨a,_,b,_,h⟩
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      assumption
    contradiction
  · intro h
    exact ⟨i,by omega,j,by omega,by simp [h]⟩

def steps (n k : Nat) : List (Name n) := List.replicate k (base n none)

def detour (n : Nat) (d) (ij : Nat × Nat) :=
  steps n ij.1 ++ (base n (some d) :: steps n ij.2)

def paths (l : Level) (n : Nat) : Route → List (List (Name n))
  | .here => [[]]
  | .far => match l with
    | .single => [steps n n]
    | .double => [[power (last n)]]
  | .shift d => match l with
    | .single => (splits n).map (detour n d)
    | .double => [[mixed (last n) d]]

def width (l : Level) (n : Nat) := match l with
  | .single => n
  | .double => 2^n

def roles (l : Level) (n : Nat) : List (RoleLaw (sig n)) := match l with
  | .single => ([] : List (RoleLaw (sig n)))
  | .double => hierarchy n

theorem concatenation (e : Name n → Rel X) (u v) (x y) :
    walk e (u++v) x y ↔ ∃ z, walk e u x z ∧ walk e v z y := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons a u ih =>
    simp only [List.cons_append,walk,ih]
    constructor
    · rintro ⟨b,p,c,q,r⟩
      exact ⟨c,⟨b,p,q⟩,r⟩
    · rintro ⟨c,⟨b,p,q⟩,r⟩
      exact ⟨b,p,c,q,r⟩

theorem repeated (m : M n) (k x y) :
    walk m.edge (steps n k) x y ↔ Line (site m).track k x y := by
  unfold steps
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,walk,ih,Line]
    rfl

def journey (m : M n) (l : Level) (r : Route) (x y) :=
  ∃ w ∈ paths l n r, walk m.edge w x y

theorem ordinary (m : M n) (r : Route) (x y) :
    journey m .single r x y ↔ (site m).thru n r x y := by
  cases r with
  | here => simp [journey,paths,walk,Site.thru]
  | far => simp [journey,paths,Site.thru,repeated]
  | shift d =>
    simp only [journey,paths,List.mem_map,Site.thru]
    constructor
    · rintro ⟨_,⟨⟨i,j⟩,h,rfl⟩,p⟩
      rw [detour,concatenation] at p
      obtain ⟨u,l,v,q,r⟩ := p
      exact ⟨i,j,u,v,(split_iff ..).mp h,(repeated ..).mp l,q,(repeated ..).mp r⟩
    · rintro ⟨i,j,u,v,h,l,q,r⟩
      exact ⟨_,⟨(i,j),(split_iff ..).mpr h,rfl⟩,(concatenation ..).mpr
        ⟨u,(repeated ..).mpr l,v,q,(repeated ..).mpr r⟩⟩

theorem contains {m : M n} {l} (h : obeys m (roles l n)) (r x y)
    (k : (site m).thru (width l n) r x y) : journey m l r x y := by
  cases l with
  | single => exact (ordinary ..).mpr k
  | double =>
    have p := (conforms m).mp h
    cases r with
    | here => exact ⟨[],List.mem_singleton_self _,k⟩
    | far => exact ⟨_,List.mem_singleton_self _,y,p.powers (last n) k,rfl⟩
    | shift d => exact ⟨_,List.mem_singleton_self _,y,p.shifts (last n) d k,rfl⟩

theorem exact_paths (g : Site) (l n r x y) (k : journey (expand g n) l r x y) :
    g.thru (width l n) r x y := by
  cases l with
  | single =>
    have e := (ordinary ..).mp k
    have edges (s) : (expand g n).edge (base n s) = g.edge s :=
      funext fun u => funext fun v => propext (at_base g n s u v)
    cases r <;> simpa [Site.thru,Site.track,Site.move,site,width,edges] using e
  | double =>
    cases r with
    | here => simpa [journey,paths,walk] using k
    | far => simpa [journey,paths,walk,at_power,Site.thru,width,last] using k
    | shift d => simpa [journey,paths,walk,at_mixed,Site.thru,width,last] using k

end ModalDL.Grid.Code
