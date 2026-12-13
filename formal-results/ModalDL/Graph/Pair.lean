import ModalDL.Graph.Stars

namespace ModalDL.Graph
open DL Balance Classical
noncomputable section
variable {C E X : Type} {v : X → Star C E} {r : Reverse E}
  {one : C → Prop} {m : Nat}

/-- Make a consistent choice of orientation on an unordered pair. -/
def pick {A : Type} (x y : A) : A := (show ∃ z, z=x ∨ z=y from ⟨x,.inl rfl⟩).choose

theorem pick_symm {A : Type} (x y : A) : pick x y=pick y x := by
  have e : (fun z => z=x ∨ z=y) = (fun z => z=y ∨ z=x) :=
    funext fun _ => propext or_comm
  have transport {p q : A → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x) (e : p=q) :
      hp.choose=hq.choose := by subst q; rfl
  exact transport _ _ e

theorem pick_diff {A : Type} {x y : A} (h : x≠y) :
    pick y x=y ↔ ¬pick x y=x := by
  have e : pick x y=x ∨ pick x y=y := (show ∃ z, z=x ∨ z=y from ⟨x,.inl rfl⟩).choose_spec
  rw [pick_symm y x]
  exact ⟨fun k p => h (p.symm.trans k),fun g => e.resolve_left g⟩

abbrev Senders (v : X → Star C E) (k) := {x // (v x).sends k}
abbrev Matcher (v : X → Star C E) (r : Reverse E) :=
  ∀ k : Key C E, Pairing (Senders v k) (Senders v (k.rev r))

namespace Matcher
variable (f : Matcher v r)

def rel (k : Key C E) (x y : X) :=
  ∃ p : Senders v k, p.val=x ∧ ((f k).to p).val=y

def join (k : Key C E) (x y : X) :=
  if pick k (k.rev r)=k then rel f k x y else rel f (k.rev r) y x

theorem reverse {k : Key C E} (h : k≠k.rev r) {x y} :
    join f (k.rev r) y x ↔ join f k x y := by
  rw [join,join,Key.twice,pick_diff h]
  split <;> simp_all

theorem exists_pair {k : Key C E} {x} (s : (v x).sends k) :
    ∃ y, join f k x y := by
  unfold join
  split
  · exact ⟨_,⟨x,s⟩,rfl,rfl⟩
  · let p : Senders v ((k.rev r).rev r) := ⟨x,by rw [Key.twice]; exact s⟩
    exact ⟨_,(f (k.rev r)).back p,rfl,congrArg Subtype.val ((f _).right p)⟩

theorem unique {k x y z} (a : join f k x y) (b : join f k x z) : y=z := by
  unfold join at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b
    obtain ⟨p,e,rfl⟩ := a
    obtain ⟨q,l,rfl⟩ := b
    rw [show p=q from Subtype.ext (e.trans l.symm)]
  · rw [if_neg h] at b
    obtain ⟨p,rfl,e⟩ := a
    obtain ⟨q,rfl,l⟩ := b
    rw [(f _).inj (Subtype.ext (e.trans l.symm))]

theorem target {k x y} (h : join f k x y) : (v y).sends (k.rev r) := by
  unfold join at h
  split at h
  · obtain ⟨p,_,rfl⟩ := h
    exact ((f k).to p).property
  · obtain ⟨p,rfl,_⟩ := h
    exact p.property

end Matcher

def Conditions.matcher (h : Conditions v one m r) (d : Encodable X) : Matcher v r :=
  fun k => Classical.choice (matchable d d (h.balances k))

end
end ModalDL.Graph
