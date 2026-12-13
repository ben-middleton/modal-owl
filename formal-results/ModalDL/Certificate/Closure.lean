import ModalDL.Automaton.Theory
import ModalDL.Graph.System

/-!
Close an explicitly selected relation under all role inclusions. The
language construction handles empty chains, inverses and arbitrary
finite derivations. A simple role only needs the local unit and
reflexivity checks on the selected relation.
-/
namespace ModalDL.Certificate
open DL Roles Target
variable {X A : Type} {s : Sig} {m : Nat} {t : Theory s m} {S : Node s m → Prop}

abbrev Rel (X : Type) (s : Sig) (m : Nat) := Node s m → X → X → Prop
variable {e : Rel X s m}

def converse (e : Rel X s m) := ∀ a x y, e a.inv x y ↔ e a y x
def closed (t : Theory s m) (e : Rel X s m) :=
  ∀ r w, target t r w → ∀ x y, walk e w x y → e r x y

def saturate (t : Theory s m) (e : Rel X s m) (r : Node s m) (x y : X) :=
  ∃ w, Language (target t) r w ∧ walk e w x y

@[simp] theorem twice (r : Node s m) : r.inv.inv=r := by
  cases r with
  | base a => cases a <;> rfl
  | aux _ b => cases b <;> rfl
  | universal => rfl

abbrev rev (w : List (Node s m)) := backwards Node.inv w

@[simp] theorem rev_append (u w : List (Node s m)) : rev (u++w)=rev w ++ rev u := by
  simp [rev,backwards]

@[simp] theorem rev_cons (r : Node s m) (w) : rev (r::w)=rev w ++ [r.inv] := by
  simp [rev,backwards]

@[simp] theorem rev_twice (w : List (Node s m)) : rev (rev w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [rev_cons,rev_append,ih,rev_cons,twice]; rfl

theorem reverse_rule {a w} (h : target t a w) : target t a.inv (rev w) := by
  obtain ⟨r,b,k⟩ := h
  refine ⟨r,b,?_⟩
  cases r <;> try contradiction
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨twice _,rev_twice _⟩

theorem reverse_rule_word {v w} (h : Derives (target t) v w) :
    Derives (target t) (rev v) (rev w) := by
  induction h with
  | nil => exact .nil
  | keep a _ ih =>
    rw [rev_cons,rev_cons]
    exact ih.append (Derives.same _)
  | use e _ _ l r =>
    rw [rev_cons,rev_append]
    exact r.append (Language.rule (reverse_rule e) l)

theorem concat (f : A → X → X → Prop) (u v : List A) (x y : X) :
    walk f (u++v) x y ↔ ∃ z, walk f u x z ∧ walk f v z y := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons a w ih =>
    simp only [List.cons_append,walk,ih]
    exact ⟨fun ⟨z,g,k,l,r⟩ => ⟨k,⟨z,g,l⟩,r⟩,fun ⟨k,⟨z,g,l⟩,r⟩ => ⟨z,g,k,l,r⟩⟩

theorem reverse_path (g : converse e) {w x y} (h : walk e w x y) :
    walk e (rev w) y x := by
  induction w generalizing x with
  | nil => exact Eq.symm h
  | cons a w ih =>
    obtain ⟨z,u,v⟩ := h
    rw [rev_cons,concat]
    exact ⟨z,ih v,x,(g a z x).mpr u,rfl⟩

theorem includes {r x y} (h : e r x y) : saturate t e r x y :=
  ⟨[r],Derives.same _,y,h,rfl⟩

theorem symmetric_closure (t : Theory s m) (g : converse e) : converse (saturate t e) := by
  have k {a x y} (h : saturate t e a x y) : saturate t e a.inv y x := by
    obtain ⟨w,d,h⟩ := h
    exact ⟨_,reverse_rule_word d,reverse_path g h⟩
  exact fun a _ _ => ⟨fun h => (twice a) ▸ k h,k⟩

theorem closure (t : Theory s m) (e : Rel X s m) : closed t (saturate t e) := by
  intro r w d x y h
  suffices ∃ v, Derives (target t) w v ∧ walk e v x y by
    obtain ⟨v,l,k⟩ := this
    exact ⟨_,Language.rule d l,k⟩
  clear d
  induction w generalizing x with
  | nil => exact ⟨[],.nil,h⟩
  | cons a w ih =>
    obtain ⟨z,⟨p,g,f⟩,l⟩ := h
    obtain ⟨u,k,b⟩ := ih z l
    exact ⟨_,g.append k,(concat ..).mpr ⟨_,f,b⟩⟩

theorem restrict_path (g : ∀ a w, target t a w → S a →
    (∀ b ∈ w, S b) ∧ ∀ x y, walk e w x y → e a x y)
    {v w} (k : Derives (target t) v w) (b : ∀ a ∈ v, S a) (x y) :
    walk e w x y → walk e v x y := by
  induction k generalizing x y with
  | nil => exact id
  | keep a _ ih =>
    exact fun ⟨z,p,q⟩ => ⟨z,p,ih (fun i h => b i (List.mem_cons_of_mem _ h)) _ _ q⟩
  | use d _ _ ih jh =>
    intro h
    obtain ⟨z,p,q⟩ := (concat ..).mp h
    obtain ⟨hw,l⟩ := g _ _ d (b _ (List.mem_cons_self ..))
    exact ⟨z,l x z (ih hw _ _ p),jh (fun i h => b i (List.mem_cons_of_mem _ h)) _ _ q⟩

theorem one_step (f : A → X → X → Prop) (a x y) : walk f [a] x y ↔ f a x y := by
  simp [walk]

theorem minimal (h : closed t e) (r x y) : saturate t e r x y ↔ e r x y := by
  refine ⟨?_,includes⟩
  rintro ⟨w,g,p⟩
  suffices ∀ v u, Derives (target t) v u → ∀ x y, walk e u x y → walk e v x y from
    (one_step ..).mp (this _ _ g x y p)
  intro v u k
  induction k with
  | nil => exact fun _ _ => id
  | keep a _ ih => exact fun _ _ ⟨z,a,b⟩ => ⟨z,a,ih _ _ b⟩
  | use d _ _ ih jh =>
    intro x y l
    obtain ⟨z,a,b⟩ := (concat ..).mp l
    exact ⟨z,h _ _ d _ _ (ih _ _ a),jh _ _ b⟩

structure SmallClosed (t : Theory s m) (e : Rel X s m) (S : Node s m → Prop) : Prop where
  self : ∀ a, target t a [] → S a → ∀ x, e a x x
  unit : ∀ a b, target t a [b] → S a → S b → ∀ x y, e b x y → e a x y

theorem unchanged (h : Simple Node.inv (target t) S) (g : SmallClosed t e S)
    {a} (sa : S a) (x y) : saturate t e a x y ↔ e a x y := by
  refine ⟨?_,includes⟩
  rintro ⟨w,d,k⟩
  apply (one_step ..).mp
  refine restrict_path (S:=S) ?_ d (by simpa using sa) _ _ k
  intro a w r s
  obtain ⟨u,v⟩ := h.down _ _ r s
  refine ⟨v,?_⟩
  match w with
  | [] => exact fun x y e => (show x=y from e) ▸ g.self a r s x
  | [b] => exact fun x y e => g.unit a b r s (v b (by simp)) x y ((one_step ..).mp e)
  | _::_::_ => simp at u

end ModalDL.Certificate
