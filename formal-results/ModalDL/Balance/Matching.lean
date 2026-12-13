import ModalDL.Balance.Realize

namespace ModalDL.Balance
open DL Classical
noncomputable section

structure Pairing (A B : Type) where
  to : A → B
  back : B → A
  left : ∀ x, back (to x)=x
  right : ∀ y, to (back y)=y

variable {A B C : Type}

def Pairing.flip (e : Pairing A B) : Pairing B A := ⟨e.back,e.to,e.right,e.left⟩

def Pairing.chain (e : Pairing A B) (f : Pairing B C) : Pairing A C :=
  ⟨fun x => f.to (e.to x),fun y => e.back (f.back y),
    fun x => by simp only [f.left,e.left],fun y => by simp only [e.right,f.right]⟩

def Pairing.make (f : A → B) (inj : ∀ x y, f x=f y → x=y) (onto : ∀ y, ∃ x, f x=y) :
    Pairing A B :=
  ⟨f,fun y => (onto y).choose,fun x => inj _ _ (onto (f x)).choose_spec,
    fun y => (onto y).choose_spec⟩

theorem Pairing.inj (f : Pairing A B) {x y} (e : f.to x=f.to y) : x=y :=
  (f.left x).symm.trans ((congrArg f.back e).trans (f.left y))

theorem Pairing.pull (f : Pairing A B) {x y} : f.to x=y ↔ f.back y=x :=
  ⟨fun h => h ▸ f.left _,fun h => h ▸ f.right _⟩

inductive Forward (f : A → B) (g : B → A) : A → Prop where
  | root {x} : (∀ y, g y ≠ x) → Forward f g x
  | next {x} : Forward f g x → Forward f g (g (f x))

/-- The two injections split the graph into components that can be
matched in the forward direction or the reverse direction. -/
theorem injections (f : A → B) (g : B → A) (i : ∀ x y, f x=f y → x=y)
    (j : ∀ x y, g x=g y → x=y) : Nonempty (Pairing A B) := by
  have src (x : A) (h : ¬Forward f g x) : ∃ y, g y=x :=
    Classical.byContradiction fun k => h (.root fun y e => k ⟨y,e⟩)
  let t (x) := if h : Forward f g x then f x else (src x h).choose
  have forth {x} (h : Forward f g x) : t x=f x := dif_pos h
  have back {x} (h : ¬Forward f g x) : g (t x)=x := by
    rw [show t x=(src x h).choose from dif_neg h]
    exact (src x h).choose_spec
  refine ⟨.make t ?_ ?_⟩
  · intro x y e
    by_cases l : Forward f g x <;> by_cases r : Forward f g y
    · exact i _ _ (by rwa [forth l,forth r] at e)
    · have a := back r
      rw [← e,forth l] at a
      exact (r (a ▸ l.next)).elim
    · have a := back l
      rw [e,forth r] at a
      exact (l (a ▸ r.next)).elim
    · exact (back l).symm.trans ((congrArg g e).trans (back r))
  · intro y
    by_cases l : Forward f g (g y)
    · generalize eq : g y=z at l
      cases l with
      | root k => exact (k y eq).elim
      | next k => exact ⟨_,(forth k).trans (j _ _ eq.symm)⟩
    · exact ⟨g y,j _ _ (back l)⟩

variable {p : A → Prop} {q : B → Prop}

def selected (h : Wide p) : Nat → List A
  | 0 => []
  | i+1 => (wide_avoid h (selected h i)).choose :: selected h i

def fresh (h : Wide p) (i : Nat) : {x // p x} :=
  ⟨(wide_avoid h (selected h i)).choose,(wide_avoid h (selected h i)).choose_spec.2⟩

theorem earlier (h : Wide p) {i j} (k : i<j) : (fresh h i).val ∈ selected h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [selected]
    by_cases z : i=j
    · subst j; exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (ih (by omega))

theorem fresh_inj (h : Wide p) (i j) (u : fresh h i=fresh h j) : i=j := by
  have avoid (k) : (fresh h k).val ∉ selected h k :=
    (wide_avoid h (selected h k)).choose_spec.1
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact (avoid j (u ▸ earlier h e)).elim
  · exact e
  · exact (avoid i (u.symm ▸ earlier h e)).elim

structure Encodable (A : Type) where
  code : A → Nat
  inj : ∀ x y, code x=code y → x=y

def Sheet.numbered (v : Sheet A) : Encodable v.Place := ⟨v.key,v.key_inj⟩

theorem realize (k : Encodable A) (p : A → Prop) :
    Nonempty (Pairing (Index (size p)) {x // p x}) := by
  cases e : size p with
  | many =>
    exact injections (fresh (big.mp e)) (fun x => k.code x.val) (fresh_inj (big.mp e))
      (fun x y h => Subtype.ext (k.inj _ _ h))
  | few n =>
    obtain ⟨xs,h,rfl⟩ := finite e
    refine ⟨Pairing.make (fun i => ⟨xs.get i,(h.exact _).mp (xs.get_mem i)⟩) ?_ ?_⟩
    · exact fun i j g => get_inj h.distinct (congrArg Subtype.val g)
    · intro y
      obtain ⟨i,f⟩ := List.mem_iff_get.mp ((h.exact _).mpr y.property)
      exact ⟨i,Subtype.ext f⟩

theorem matchable (e : Encodable A) (d : Encodable B) (h : size p=size q) :
    Nonempty (Pairing {x // p x} {y // q y}) := by
  have r := realize e p
  rw [h] at r
  exact ⟨(Classical.choice r).flip.chain (Classical.choice (realize d q))⟩

end
end ModalDL.Balance
