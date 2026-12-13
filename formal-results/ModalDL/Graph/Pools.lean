import ModalDL.Graph.Pair

/-! Use three disjoint groups of targets per abundant colour. An
unpaired request goes to the next group cyclically. Two candidates per
list position suffice, since at most one returning edge can have any
one target colour. -/
namespace ModalDL.Graph
open DL Balance Classical
noncomputable section
variable {C E X : Type} {v : X → Star C E} {r : Reverse E}
  {one : C → Prop} {m : Nat}

def Plenty (v : X → Star C E) (m : Nat) (c : C) :=
  Count (quota m) (fun x => (v x).src=c)

namespace Plenty
variable {c : C}

def atIndex (g : Plenty v m c) (i : Fin (quota m)) : X := g.choose i
theorem colour (g : Plenty v m c) (i) : (v (g.atIndex i)).src=c := g.choose_spec.1 i
theorem inj (g : Plenty v m c) {i j} (h : g.atIndex i=g.atIndex j) : i=j :=
  g.choose_spec.2 i j h

def phase (m : Nat) (v : X → Star C E) (x : X) : Nat :=
  if e : ∃ (k : Plenty v m (v x).src) (i : Fin (quota m)), k.atIndex i=x
  then e.choose_spec.choose.val%3 else 0

theorem phase_lt (m : Nat) (v : X → Star C E) (x : X) : phase m v x < 3 := by
  rw [phase]; split
  · exact Nat.mod_lt _ (by decide)
  decide

theorem phase_at (g : Plenty v m c) (i) : phase m v (g.atIndex i)=i.val%3 := by
  generalize h : g.atIndex i=x
  have e := g.colour i
  rw [h] at e
  subst c
  have u : ∃ (k : Plenty v m (v x).src) (j : Fin (quota m)), k.atIndex j=x := ⟨g,i,h⟩
  rw [phase,dif_pos u,g.inj (u.choose_spec.choose_spec.trans h.symm)]

def slotFor (x : X) (i : Fin m) (b : Bool) : Fin (quota m) :=
  ⟨3*(2*i.val+b.toNat)+((phase m v x+1)%3),by
    have l : b.toNat≤1 := by cases b <;> decide
    unfold quota; omega⟩

def candidate (g : Plenty v m c) (x) (i : Fin m) (b) := g.atIndex (slotFor (v:=v) x i b)

theorem pattern (g : Plenty v m c) (x i b) :
    phase m v (g.candidate x i b)=(phase m v x+1)%3 := by
  rw [candidate,phase_at,slotFor]; simp only; omega

theorem separate (g : Plenty v m c) (x i j b t)
    (e : g.candidate x i b=g.candidate x j t) : i=j ∧ b=t := by
  have k := congrArg Fin.val (g.inj e)
  simp only [slotFor] at k
  cases b <;> cases t <;> simp [Bool.toNat] at k ⊢ <;> first | omega | (apply Fin.ext; omega)

end Plenty

namespace Conditions
variable (g : Conditions v one m r)

include g in
theorem plenty {x} {i : (v x).Pos} (a : ¬one ((v x).dest i)) :
    Plenty v m ((v x).dest i) := by
  obtain ⟨y,k⟩ := g.occurs x i
  rw [← k] at a ⊢
  exact g.many y a

theorem avoids (f : Matcher v r) (x) (i : (v x).Pos) (t : Plenty v m ((v x).dest i)) :
    ∃ b, ∀ j : (v x).Pos, (v x).shared j →
      ¬Matcher.join f ((v x).key j) x (t.candidate x (Fin.castLE (g.valid x).length i) b) := by
  let k := Fin.castLE (g.valid x).length i
  let good (b) := ∀ j : (v x).Pos, (v x).shared j →
    ¬Matcher.join f ((v x).key j) x (t.candidate x k b)
  by_cases h : good false
  · exact ⟨false,h⟩
  obtain ⟨j,e⟩ := not_forall.mp h
  obtain ⟨u,vj⟩ := not_imp.mp e
  have a := not_not.mp vj
  refine ⟨true,?_⟩
  intro l b c
  have eq {w : Bool} {p : (v x).Pos} (s : Matcher.join f ((v x).key p) x (t.candidate x k w)) :
      (v x).dest p=(v x).dest i := by
    obtain ⟨q,_,d⟩ := Matcher.target f s
    have z := congrArg Key.src d
    exact z.symm.trans (t.colour _)
  have l' := (g.valid x).separate j l ((eq a).trans (eq c).symm) (.inr ⟨u,b⟩)
  subst l
  have z := t.separate x k k false true (Matcher.unique f a c)
  exact Bool.false_ne_true z.2

end Conditions
end
end ModalDL.Graph
