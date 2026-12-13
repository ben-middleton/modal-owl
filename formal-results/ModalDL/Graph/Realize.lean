import ModalDL.Graph.Routes

namespace ModalDL.Graph.Conditions
open DL Balance Classical
noncomputable section
variable {C E X : Type} {v : X → Star C E} {r : Reverse E}
  {one : C → Prop} {m : Nat} {g : Conditions v one m r} {f : Matcher v r}
  {x y : X} {i j : (v x).Pos}

theorem Route.apart (a : g.Route f x i x) : False := by
  have z := (g.valid x).unequal i
  have k : ¬(one ((v x).dest i) ∨ (v x).shared i) := fun u => z u a.colour.symm
  obtain ⟨u,w⟩ := not_or.mp k
  have h := a.phase w (a.colour.symm ▸ u) u
  omega

theorem Route.mate (a : g.Route f x i y) (s : (v x).shared i) :
    ∃ j : (v y).Pos, (v y).shared j ∧ g.aim f y j=x ∧ (v y).link j=r.inv ((v x).link i) := by
  have e : (v x).key i ≠ ((v x).key i).rev r :=
    fun h => (g.valid x).unequal i (.inr s) (congrArg Key.dest h)
  have p := a.matched s
  obtain ⟨j,b,h⟩ := Matcher.target f p
  have k := (g.spec f y j).matched b
  rw [h] at k
  exact ⟨j,b,Matcher.unique f k ((Matcher.reverse f e).mpr p),congrArg Key.edge h⟩

theorem Route.unilateral (a : g.Route f x i y) (b : g.Route f x j y)
    (s : ¬(v x).shared i) (t : (v x).shared j) : False := by
  have d := a.colour.symm.trans b.colour
  by_cases u : one ((v x).dest i)
  · exact s (((g.valid x).separate i j d (.inl u)).symm ▸ t)
  by_cases k : one (v x).src
  · obtain ⟨l,_,e⟩ := Matcher.target f (b.matched t)
    exact a.no_ask s k ⟨l,congrArg Key.dest e⟩
  obtain ⟨_,_,_,q⟩ := a.large s k u
  exact q j t (b.matched t)

theorem same_candidate {a b : C} (u : Plenty v m a) (z : Plenty v m b) (e : a=b)
    {i j p q} (h : u.candidate x i p=z.candidate x j q) : i=j := by
  subst b
  exact (u.separate _ _ _ _ _ h).1

theorem Route.unique (a : g.Route f x i y) (b : g.Route f x j y) : i=j := by
  have d := a.colour.symm.trans b.colour
  by_cases u : one ((v x).dest i)
  · exact (g.valid x).separate i j d (.inl u)
  by_cases s : (v x).shared i
  · by_cases t : (v x).shared j
    · exact (g.valid x).separate i j d (.inr ⟨s,t⟩)
    exact (b.unilateral a t s).elim
  by_cases t : (v x).shared j
  · exact (a.unilateral b s t).elim
  by_cases k : one (v x).src
  · have h := (a.small s k _ d).trans (b.small t k _ rfl).symm
    have e := (g.supply x _ k).choose_spec.2 _ _ h
    exact (remember i _ s d).symm.trans
      ((congrArg (List.get _) e).trans (remember j _ t rfl))
  obtain ⟨p,_,k₁,_⟩ := a.large s k u
  obtain ⟨q,_,k₂,_⟩ := b.large t k (d ▸ u)
  have r := same_candidate p q d (k₁.symm.trans k₂)
  exact Fin.ext (congrArg (Fin.val (n:=m)) r)

theorem Route.reflected {k : (v y).Pos} (a : g.Route f x i y) (b : g.Route f y k x) :
    (v x).shared i := by
  by_cases t : (v y).shared k
  · obtain ⟨j,h,e,_⟩ := b.mate t
    have p := g.spec f x j
    rw [e] at p
    exact (p.unique a) ▸ h
  apply Classical.byContradiction
  intro s
  have u : ¬one (v x).src := fun e => a.no_ask s e ⟨k,b.colour.symm⟩
  have z : ¬one (v y).src := fun e => b.no_ask t e ⟨i,a.colour.symm⟩
  have p := a.phase s u (a.colour ▸ z)
  have q := b.phase t z (b.colour ▸ u)
  omega

def build (g : Conditions v one m r) (f : Matcher v r) : Wiring v r where
  aim := g.aim f
  colour := fun x i => (g.spec f x i).colour
  separate := by
    intro x i j e
    have p := g.spec f x i
    rw [e] at p
    exact p.unique (g.spec f x j)
  different := by
    intro x i e
    have p := g.spec f x i
    rw [e] at p
    exact p.apart
  paired := by
    intro x i e
    obtain ⟨j,_,t,h⟩ := (g.spec f x i).mate e
    exact ⟨j,t,h⟩
  no_return := by
    intro x i y j e k
    have p := g.spec f x i
    have q := g.spec f y j
    rw [e] at p
    rw [k] at q
    exact p.reflected q

def realize (g : Conditions v one m r) (numbered : Encodable X) : Wiring v r :=
  g.build (g.matcher numbered)

end
end ModalDL.Graph.Conditions
