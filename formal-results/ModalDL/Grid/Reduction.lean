import ModalDL.Grid.Words

namespace ModalDL.Grid.Code
open DL Lower Time
variable {n : Nat}

def along (p : C n) : List (Name n) → C n
  | [] => p
  | r::rs => .neg (.ex (.fwd r) (.neg (along p rs)))

def inclusion (r : Rule) (v : List (Name n)) : Sub n :=
  (compile n r.pre,along (compile n r.post) v)

def clauses (l : Level) (n : Nat) (r : Rule) :=
  (paths l n r.kind).map (inclusion r)

def seed (t : Tiles) (l : Level) (n : Nat) (w : List Bool) : Seed where
  sig := sig n
  roles := roles l n
  sub := (rules t w).flatMap (clauses l n)
  goal := compile n .goal

theorem safe_along (p) (rs : List (Name n)) :
    (along (compile n p) rs).safe allowed := by
  induction rs with
  | nil => exact safe _
  | cons _ _ ih => exact ih

theorem legal (t l n w) : (hardInputs l).legal (seed t l n w) := by
  have proper' : ∀ r ∈ roles l n, Proper r := by
    cases l
    · simp [roles]
    exact proper
  obtain ⟨h,g⟩ := valid proper'
  refine ⟨⟨allowed,h,g,safe _,?_⟩,?_⟩
  · intro p e
    obtain ⟨r,_,k⟩ := List.mem_flatMap.mp e
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
    exact ⟨safe _,safe_along _ _⟩
  · rintro rfl; rfl

theorem along_iff (m : M n) (p rs x) :
    m.holds (along p rs) x ↔ ∀ y, walk m.edge rs x y → m.holds p y := by
  induction rs generalizing x with
  | nil => simp [along,walk]
  | cons r rs ih =>
    simp only [along,Model.holds,Role.eval,ih,walk]
    constructor
    · rintro h y ⟨z,k,l⟩
      exact Classical.byContradiction fun f => h ⟨z,k,fun g => f (g y l)⟩
    · rintro h ⟨z,k,l⟩
      exact l (fun y g => h y ⟨z,k,g⟩)

def legalSub (m : M n) (l : Level) (r : Rule) :=
  ∀ p ∈ clauses l n r, ∀ x, m.holds p.1 x → m.holds p.2 x

theorem read {m : M n} {l} (h : obeys m (roles l n)) {r} (ok : legalSub m l r) :
    (site m).meets (width l n) r := by
  intro x a y k
  obtain ⟨u,g,v⟩ := contains h r.kind x y k
  have e := ok _ (List.mem_map_of_mem (f:=inclusion r) g) x ((formula ..).mpr a)
  exact (formula ..).mp ((along_iff ..).mp e y v)

theorem actual (g : Site) (p) (x) :
    (expand g n).holds (compile n p) x ↔ g.truth p x := by
  rw [formula]
  induction p generalizing x with
  | unique s => simp [Site.truth,site,at_base]; rfl
  | some s p ih =>
    rw [Site.truth,Site.truth]
    simp only [ih]
    simp only [site,at_base]
    rfl
  | atom => simp [Site.truth,site,expand]
  | neg _ ih => exact not_congr (ih x)
  | both _ _ ih jh => exact and_congr (ih x) (jh x)
  | _ => rfl

theorem write (g : Site) (l n) {r} (h : g.meets (width l n) r) :
    legalSub (expand g n) l r := by
  intro p e x a
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp e
  exact (along_iff ..).mpr (fun y v => (actual ..).mpr
    (h x ((actual ..).mp a) y (exact_paths _ _ _ _ _ _ ⟨u,k,v⟩)))

theorem correct (t l n w) :
    (seed t l n w).positive ↔ Nonempty (Tiling t w (side (width l n))) := by
  rw [grid_iff]
  constructor
  · rintro ⟨m,s⟩
    obtain ⟨x,h⟩ := s.witness
    refine ⟨site m,?_,x,(formula ..).mp h⟩
    intro r hr
    exact read s.roles (fun p e => s.sub p (List.mem_flatMap.mpr ⟨r,hr,e⟩))
  · rintro ⟨g,s,x,p⟩
    refine ⟨expand g n,?_,?_,x,(actual ..).mpr p⟩
    · change obeys _ (roles l n)
      cases l
      · simp [obeys,roles]
      exact (conforms _).mpr (satisfies ..)
    · intro r hr
      obtain ⟨u,h,k⟩ := List.mem_flatMap.mp hr
      exact write g l n (s u h) r k

end ModalDL.Grid.Code
