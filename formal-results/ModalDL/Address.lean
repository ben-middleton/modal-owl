import ModalDL.QuerySize

/-! Short addresses for the local witnesses. One bit names a kind of
obligation, unary selectors choose the individual and requested operand,
and the remaining m bits record an unnamed vector. Invalid strings simply
index additional copies of the point template.

Functional properties link two centres when a single 1-bit is erased.
No property in this construction is the head of a role chain. -/
namespace ModalDL.Address

inductive Column (n m : Nat)
  | point | goal | subject (a : Fin n) | request (i : Fin m) | bit (j : Fin m)
  deriving DecidableEq

abbrev Code (n m : Nat) := Column n m → Bool
variable {n m : Nat}

def columns (n m : Nat) : List (Column n m) :=
  [.point,.goal] ++ (List.finRange n).map .subject ++
    (List.finRange m).map .request ++ (List.finRange m).map .bit

@[simp] theorem mem_columns (j : Column n m) : j ∈ columns n m := by
  cases j <;> simp [columns]

theorem width (n m : Nat) : (columns n m).length = 2+n+m+m := by
  simp [columns]; omega

def write : Need n m → Code n m
  | .point, c => decide (c = .point)
  | .goal, c => decide (c = .goal)
  | .named a i, c => decide (c = .subject a ∨ c = .request i)
  | .other v _, .bit j => v j
  | .other _ i, c => decide (c = .request i)

theorem injective (q r : Need n m) (h : write q = write r) : q = r := by
  have p := congrFun h .point
  have g := congrFun h .goal
  have s (a) := congrFun h (.subject a)
  have i (j) := congrFun h (.request j)
  have t (j) := congrFun h (.bit j)
  cases q <;> cases r <;> simp [write] at p g s i t ⊢
  · rename_i a k b l
    exact ⟨(s a).mp rfl,(i k).mp rfl⟩
  · rename_i u k v l
    exact ⟨funext t,(i k).mp rfl⟩

/-- Used only in the model construction, so no search over codes is part
of the polynomial reduction. -/
noncomputable def read (t : Code n m) : Need n m := by
  classical
  exact if h : ∃ q, write q = t then Classical.choose h else .point

@[simp] theorem read_write (q : Need n m) : read (write q) = q := by
  have h : ∃ r, write r = write q := ⟨q,rfl⟩
  rw [read,dif_pos h]
  exact injective _ _ (Classical.choose_spec h)

def erase (i : Column n m) (t : Code n m) : Code n m :=
  fun j => if j = i then false else t j

def full (i : Column n m) (t : Code n m) : Code n m :=
  fun j => if j = i then true else t j

theorem full_erase (i : Column n m) (t : Code n m) (h : t i = true) :
    full i (erase i t) = t := by
  funext j
  by_cases e : j = i <;> simp [full,erase,e,h]

theorem erase_iff (i : Column n m) (t u : Code n m) :
    erase i t = u ↔ u i = false ∧ ∀ j, j ≠ i → t j = u j := by
  constructor
  · rintro rfl
    exact ⟨by simp [erase],fun j h => by simp [erase,h]⟩
  · rintro ⟨z,h⟩
    funext j
    by_cases e : j = i
    · simp [erase,e,z]
    · simp [erase,e,h j e]

/-- The consequences of the address axioms, written independently of the
concrete choice of concept and role alphabet. -/
structure Scheme (X : Type) (n m : Nat) where
  code : X → Code n m
  centre : X → Prop
  anchor : X
  step : Column n m → X → X → Prop
  zero : ∀ x, centre x → (∀ i, code x i = false) → x = anchor
  parent : ∀ x, centre x → ∀ i, code x i = true →
    ∃ y, centre y ∧ step i y x ∧ erase i (code x) = code y
  single : ∀ i y, centre y → ∀ a b, step i y a → step i y b → a = b

namespace Scheme
variable {X : Type} (z : Scheme X n m)

private theorem clear (js : List (Column n m)) (a b : X)
    (ha : z.centre a) (hb : z.centre b) (eq : z.code a = z.code b)
    (support : ∀ j, z.code a j = true → j ∈ js) : a = b := by
  induction js generalizing a b with
  | nil =>
    have no (j) : z.code a j = false := by
      cases h : z.code a j
      · rfl
      · exact (List.not_mem_nil (support j h)).elim
    exact (z.zero a ha no).trans (z.zero b hb (fun j => eq ▸ no j)).symm
  | cons j js ih =>
    cases h : z.code a j with
    | false =>
      refine ih a b ha hb eq (fun k hk => (List.mem_cons.mp (support k hk)).resolve_left ?_)
      intro e
      subst k
      exact Bool.false_ne_true (h.symm.trans hk)
    | true =>
      obtain ⟨x,hx,ax,ex⟩ := z.parent a ha j h
      obtain ⟨y,hy,by',ey⟩ := z.parent b hb j (eq ▸ h)
      have same : x = y := by
        apply ih x y hx hy (by rw [← ex,← ey,eq])
        intro k hk
        rw [← ex,erase] at hk
        by_cases e : k = j
        · simp [e] at hk
        · rw [if_neg e] at hk
          exact (List.mem_cons.mp (support k hk)).resolve_left e
      subst y
      exact z.single j x hx a b ax by'

theorem unique {a b : X} (ha : z.centre a) (hb : z.centre b)
    (eq : z.code a = z.code b) : a = b :=
  z.clear (columns n m) a b ha hb eq (fun j _ => mem_columns j)

end Scheme
end ModalDL.Address
