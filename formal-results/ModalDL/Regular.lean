import ModalDL.Hierarchy

/-! A regularity certificate uses ranks and mutual paths of unit
inclusions. Equivalent orientations are allowed at either end of a
recursive rule. Nonrecursive inclusions must strictly increase rank. -/
namespace ModalDL.Roles
open DL Target
variable {A B : Type} {s : Sig} {m : Nat}

inductive Up (R : Rules A) : A → A → Prop
  | refl (a) : Up R a a
  | next {a b c} : Up R a b → R c [b] → Up R a c

def Same (R : Rules A) (a b : A) := Up R a b ∧ Up R b a

def Lower (rank : A → Nat) (r : A) (w : List A) :=
  ∀ a ∈ w, rank a < rank r

inductive Shape (R : Rules A) (rank : A → Nat) (r : A) : List A → Prop
  | strict {w} : Lower rank r w → Shape R rank r w
  | left {a w} : Same R a r → Lower rank r w → Shape R rank r (a::w)
  | right {a w} : Same R a r → Lower rank r w → Shape R rank r (w ++ [a])
  | trans {a b} : Same R a r → Same R b r → Shape R rank r [a,b]

structure Ordered (inv : A → A) (R : Rules A) (rank : A → Nat) : Prop where
  inverse : ∀ a, rank (inv a) = rank a
  unit : ∀ a b, R b [a] → rank a ≤ rank b
  form : ∀ a w, R a w → Shape R rank a w

def Regular (inv : A → A) (R : Rules A) := ∃ rank, Ordered inv R rank

/-- The certificate can conservatively exclude more roles from counting.
Every certified role is simple, since membership propagates down all
unit inclusions and excludes all chain heads. -/
structure Simple (inv : A → A) (R : Rules A) (S : A → Prop) : Prop where
  inverse : ∀ a, S (inv a) ↔ S a
  down : ∀ r w, R r w → S r → w.length ≤ 1 ∧ ∀ a ∈ w, S a

variable {R : Rules A} {T : Rules B} {p : A → Nat} {q : B → Nat}

theorem up_map (f : A → B) (h : ∀ r w, R r w → T (f r) (w.map f))
    {a b} (e : Up R a b) : Up T (f a) (f b) := by
  induction e with
  | refl => exact .refl _
  | next _ v ih => exact .next ih (h _ _ v)

theorem shape_map (f : A → B) (h : ∀ r w, R r w → T (f r) (w.map f))
    (less : ∀ a b, p a < p b → q (f a) < q (f b))
    {r w} (e : Shape R p r w) : Shape T q (f r) (w.map f) := by
  have eq {a b} (u : Same R a b) : Same T (f a) (f b) :=
    ⟨up_map f h u.1,up_map f h u.2⟩
  have low {u} (l : Lower p r u) : Lower q (f r) (u.map f) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact less _ _ (l y hy)
  cases e with
  | strict l => exact .strict (low l)
  | left a l => exact .left (eq a) (low l)
  | right a l =>
    rw [List.map_append]
    exact .right (eq a) (low l)
  | trans a b => exact .trans (eq a) (eq b)

def bump (p : Role s → Nat) : Node s m → Nat
  | .base a => p a + 1
  | _ => 0

def allow (S : Role s → Prop) : Node s m → Prop
  | .base a => S a
  | .aux _ _ => True
  | .universal => False

variable {U : Rules (Role s)}

theorem extend_order {rank : Role s → Nat} (o : Ordered Role.inv U rank) :
    Ordered Node.inv (Extend (m:=m) U) (bump rank) := by
  constructor
  · intro a
    cases a <;> simp [Node.inv,bump,o.inverse]
  · intro a b e
    generalize eq : [a] = w at e
    cases e with
    | old h =>
      rename_i r u
      cases u with
      | nil => contradiction
      | cons x xs =>
        cases xs with
        | nil => cases eq; exact Nat.succ_le_succ (o.unit _ _ h)
        | cons => simp at eq
    | localTop => simp [pair] at eq
    | unitTop => cases eq; exact Nat.le_refl _
  · intro a w e
    cases e with
    | old h =>
      exact shape_map Node.base (fun _ _ => Extend.old)
        (fun _ _ l => Nat.succ_lt_succ l) (o.form _ _ h)
    | localTop =>
      apply Shape.strict
      intro a ha
      simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> exact Nat.succ_pos _
    | unitTop => exact .left ⟨.refl _,.refl _⟩ (by simp [Lower])

theorem extend_simple {S : Role s → Prop} (e : Simple Role.inv U S) (top : ¬S .top) :
    Simple Node.inv (Extend (m:=m) U) (allow S) := by
  constructor
  · intro a
    cases a <;> simp [Node.inv,allow,e.inverse]
  · intro r w hw sr
    cases hw with
    | old h =>
      obtain ⟨l,k⟩ := e.down _ _ h sr
      refine ⟨by rw [List.length_map]; exact l,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact k x hx
    | localTop | unitTop => exact (top sr).elim

theorem pack_regular (t : Flat s m) (r : Regular Role.inv (source t.task.roles)) :
    Regular Node.inv (target (pack t)) := by
  rw [target_packed]
  obtain ⟨p,h⟩ := r
  exact ⟨_,extend_order h⟩

end ModalDL.Roles
