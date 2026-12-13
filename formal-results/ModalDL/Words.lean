import ModalDL.Profile

/-! The language of an oriented role is the set of frontiers of all
finite derivations from that role. We allow empty words. Each old
universal letter can be replaced, independently, by the two home
orientations. -/
namespace ModalDL.Roles
open DL Target
variable {A B : Type} {s : Sig} {m : Nat} {R : Rules A}

inductive Derives (R : Rules A) : List A → List A → Prop
  | nil : Derives R [] []
  | keep (a : A) {xs u} : Derives R xs u → Derives R (a :: xs) (a :: u)
  | use {a rule xs v u} : R a rule → Derives R rule v → Derives R xs u →
      Derives R (a :: xs) (v ++ u)

def Language (R : Rules A) (a : A) (w : List A) := Derives R [a] w

theorem Derives.same (xs : List A) : Derives R xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ h => exact .keep x h

theorem Derives.append {xs ys u v : List A} (h : Derives R xs u) (g : Derives R ys v) :
    Derives R (xs ++ ys) (u ++ v) := by
  induction h with
  | nil => exact g
  | keep a _ ih => exact .keep a ih
  | use e p _ _ ih =>
    rw [List.append_assoc]
    exact .use e p ih

theorem Language.rule {a w u} (r : R a w) (h : Derives R w u) : Language R a u := by
  simpa only [List.append_nil] using (Derives.use r h .nil)

theorem Derives.terminal {xs u : List A} (h : Derives R xs u)
    (z : ∀ a ∈ xs, ∀ w, ¬R a w) : u = xs := by
  induction h with
  | nil => rfl
  | keep a _ ih => exact congrArg (a :: ·) (ih (fun x hx => z x (List.mem_cons_of_mem _ hx)))
  | use e => exact (z _ (List.mem_cons_self ..) _ e).elim

/-- A substitution of finite strings for letters. -/
inductive Subst (b : A → List B → Prop) : List A → List B → Prop
  | nil : Subst b [] []
  | cons {a xs v u} : b a v → Subst b xs u → Subst b (a::xs) (v++u)

namespace Subst
variable {b : A → List B → Prop}

theorem append {xs ys u v} (h : Subst b xs u) (g : Subst b ys v) :
    Subst b (xs++ys) (u++v) := by
  induction h with
  | nil => exact g
  | cons e _ ih =>
    rw [List.append_assoc]
    exact .cons e ih

theorem split {xs ys w} (h : Subst b (xs++ys) w) :
    ∃ u v, w = u++v ∧ Subst b xs u ∧ Subst b ys v := by
  induction xs generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons x xs ih =>
    cases h with
    | cons e f =>
      obtain ⟨u,v,rfl,a,b⟩ := ih f
      exact ⟨_,_,(List.append_assoc ..).symm,.cons e a,b⟩

theorem single {a w} (h : b a w) : Subst b [a] w :=
  by simpa using (Subst.cons h .nil)

end Subst

inductive Block : Role s → List (Node s m) → Prop
  | original (a) : Block a [.base a]
  | via : Block .top (pair s m)

variable {U : Rules (Role s)} {xs : List (Role s)} {u : List (Node s m)}

theorem expand_word {w} (h : Derives U xs w) (g : Subst Block w u) :
    Derives (Extend U) (xs.map .base) u := by
  induction h generalizing u with
  | nil => cases g; exact .nil
  | keep a _ ih =>
    cases g with
    | cons e k =>
      cases e with
      | original => exact .keep _ (ih k)
      | via => exact .use .localTop (.same _) (ih k)
  | use e _ _ ih jh =>
    obtain ⟨x,y,rfl,p,q⟩ := g.split
    exact .use (.old e) (ih p) (jh q)

theorem homes {w : List (Node s m)} (e : Derives (Extend U) (pair s m) w) : w = pair s m := by
  apply e.terminal
  intro x hx v g
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> cases g

theorem shrink_word {ys} (h : Derives (Extend U) ys u) (e : ys = xs.map .base) :
    ∃ w, Derives U xs w ∧ Subst Block w u := by
  induction h generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨_,.nil,.nil⟩
    | cons => contradiction
  | keep a _ ih =>
    cases xs with
    | nil => contradiction
    | cons r xs =>
      cases e
      obtain ⟨w,l,g⟩ := ih rfl
      exact ⟨_,.keep r l,.cons (.original r) g⟩
  | use rule first _ ih jh =>
    cases xs with
    | nil => contradiction
    | cons r xs =>
      cases e
      obtain ⟨v,l,g⟩ := jh rfl
      cases rule with
      | old a =>
        obtain ⟨w,k,p⟩ := ih rfl
        exact ⟨_,.use a k l,p.append g⟩
      | unitTop =>
        obtain ⟨w,k,p⟩ := ih (xs:=[.top]) rfl
        exact ⟨_,k.append l,p.append g⟩
      | localTop =>
        rw [homes first]
        exact ⟨_,.keep _ l,.cons .via g⟩

theorem extension (r : Role s) (u : List (Node s m)) :
    Language (Extend U) (.base r) u ↔ ∃ w, Language U r w ∧ Subst Block w u :=
  ⟨fun h => shrink_word (xs:=[r]) h rfl,fun ⟨_,h,g⟩ => expand_word h g⟩

theorem fresh_language (a : Node s m) (e : ∀ r, a ≠ .base r) (u : List (Node s m)) :
    Language (Extend U) a u ↔ u = [a] := by
  constructor
  · intro h
    apply Derives.terminal h
    intro x hx w g
    have eq := List.mem_singleton.mp hx
    subst x
    cases g <;> exact (e _ rfl).elim
  · rintro rfl
    exact .same _

end ModalDL.Roles
