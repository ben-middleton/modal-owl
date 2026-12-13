import ModalDL.Regex.Invariant

namespace ModalDL.Roles
variable {A : Type} {U : Rules A} {a b c : A} {p : A → Nat} {inv : A → A} {w : List A}

theorem Up.trans (h : Up U a b) (g : Up U b c) : Up U a c := by
  induction g with
  | refl => exact h
  | next _ e ih => exact .next ih e

theorem Up.include (h : Up U a b) (g : Language U a w) : Language U b w := by
  induction h with
  | refl => exact g
  | next _ e ih => exact Language.rule e ih

theorem Same.flip (h : Same U a b) : Same U b a := ⟨h.2,h.1⟩

theorem Same.trans (h : Same U a b) (g : Same U b c) : Same U a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem Same.refl (a : A) : Same U a a := ⟨.refl _,.refl _⟩

theorem Up.le (g : Ordered inv U p) (h : Up U a b) : p a ≤ p b := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ e ih => exact Nat.le_trans ih (g.unit _ _ e)

theorem Same.eq_rank (g : Ordered inv U p) (h : Same U a b) : p a = p b :=
  Nat.le_antisymm (h.1.le g) (h.2.le g)

theorem Subst.unit_inv {u : A → List A → Prop} (h : Subst u [a] w) : u a w := by
  cases h with
  | cons g e => cases e; simpa

theorem Subst.derives {q : A → List A → Prop} (h : ∀ a w, q a w → Language U a w)
    {xs} (e : Subst q xs w) : Derives U xs w := by
  induction e with
  | nil => exact .nil
  | cons g _ ih => exact (h _ _ g : Derives U [_] _).append ih

end ModalDL.Roles

namespace ModalDL.Regex

/-! Closure under arbitrary prefixes, suffixes and optional transitivity.
The latter requires at least one base factor, including when epsilon
is absent from the language. -/
variable {A : Type}

structure Closed (p d s : Lang A) (t : Prop) (q : Lang A) : Prop where
  body : ∀ w, d w → q w
  pre : ∀ u v, p u → q v → q (u++v)
  post : ∀ u v, q u → s v → q (u++v)
  trans : t → ∀ u v, q u → q v → q (u++v)

def core (p d s : E A) := (p.star).seq (d.seq s.star)
def close (p d s : E A) (t : Bool) :=
  let b := core p d s
  if t then b.seq b.star else b

variable (p d s : E A) (t : Bool)

theorem base_closed : Closed p.accepts d.accepts s.accepts False (core p d s).accepts where
  body w h := ⟨[],_,rfl,.nil,w,[],(List.append_nil _).symm,h,.nil⟩
  pre := by
    rintro u _ h ⟨x,y,rfl,a,b⟩
    exact ⟨_,_,(List.append_assoc ..).symm,.add h a,b⟩
  post := by
    rintro _ v ⟨x,_,rfl,a,⟨y,z,rfl,b,c⟩⟩ e
    rw [List.append_assoc,List.append_assoc]
    exact ⟨x,_,rfl,a,y,_,rfl,b,Many.append c (.once e)⟩
  trans := False.elim

theorem plus_closed {p d s b : Lang A} (h : Closed p d s False b) :
    Closed p d s True (dot b (Many b)) := by
  have single {x} (e : b x) : dot b (Many b) x := ⟨x,[],(List.append_nil _).symm,e,.nil⟩
  constructor
  · intro w e
    exact single (h.body w e)
  · rintro u _ e ⟨x,y,rfl,a,g⟩
    exact ⟨_,_,(List.append_assoc ..).symm,h.pre _ _ e a,g⟩
  · rintro _ v ⟨x,y,rfl,a,g⟩ e
    induction g generalizing x with
    | nil =>
      rw [List.append_nil]
      exact single (h.post _ _ a e)
    | @add u w q _ ih =>
      obtain ⟨i,j,f,k,l⟩ := ih u q
      rw [List.append_assoc,f]
      exact ⟨_,_,rfl,a,Many.add k l⟩
  · rintro _ _ _ ⟨x,y,rfl,a,g⟩ ⟨u,v,rfl,k,l⟩
    exact ⟨_,_,List.append_assoc ..,a,g.append (.add k l)⟩

theorem close_closed :
    Closed p.accepts d.accepts s.accepts (t=true) (close p d s t).accepts := by
  cases t with
  | false =>
    have h := base_closed p d s
    exact ⟨h.body,h.pre,h.post,by simp⟩
  | true =>
    have h := plus_closed (base_closed p d s)
    exact ⟨h.body,h.pre,h.post,fun _ => h.trans trivial⟩

theorem minimal {q : Lang A} (h : Closed p.accepts d.accepts s.accepts (t=true) q) :
    ∀ w, (close p d s t).accepts w → q w := by
  have one : ∀ w, (core p d s).accepts w → q w := by
    rintro _ ⟨x,_,rfl,a,⟨y,z,rfl,b,c⟩⟩
    exact Many.pre a h.pre (Many.snoc c h.post (h.body y b))
  unfold close
  dsimp only
  split
  · rename_i g
    rintro _ ⟨x,y,rfl,a,b⟩
    exact Many.snoc b (fun _ _ p e => h.trans g _ _ p (one _ e)) (one _ a)
  · exact one

theorem close_size : (close p d s t).size ≤ 10+2*(p.size+d.size+s.size) := by
  cases t <;> simp [close,core,E.size] <;> omega

end ModalDL.Regex
