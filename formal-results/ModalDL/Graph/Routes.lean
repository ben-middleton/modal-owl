import ModalDL.Graph.Pools

namespace ModalDL.Graph.Conditions
open DL Balance Classical
noncomputable section
variable {C E X : Type} {v : X → Star C E} {r : Reverse E}
  {one : C → Prop} {m : Nat} (g : Conditions v one m r) (f : Matcher v r)

def owned (x : X) (c : C) (k : one (v x).src) := (g.supply x c k).choose

def ticket {x} (i : (v x).Pos) (c : C) (a : ¬(v x).shared i) (e : (v x).dest i=c) :
    Fin ((v x).requests c).length :=
  ⟨((v x).requests c).idxOf i,List.idxOf_lt_length (((v x).member c i).mpr ⟨a,e⟩)⟩

theorem remember {x} (i : (v x).Pos) (c) (a : ¬(v x).shared i) (e : (v x).dest i=c) :
    ((v x).requests c).get (ticket i c a e) = i := at_idx (((v x).member c i).mpr ⟨a,e⟩)

def index (x) (i : (v x).Pos) := Fin.castLE (g.valid x).length i

structure Route (x : X) (i : (v x).Pos) (y : X) : Prop where
  colour : (v y).src=(v x).dest i
  matched : (v x).shared i → Matcher.join f ((v x).key i) x y
  small : ∀ (h : ¬(v x).shared i) (k : one (v x).src) c (e : (v x).dest i=c),
    g.owned x c k (ticket i c h e) = y
  large : ¬(v x).shared i → ¬one (v x).src → ¬one ((v x).dest i) →
    ∃ (t : Plenty v m ((v x).dest i)) (b : Bool), y=t.candidate x (g.index x i) b ∧
      ∀ j : (v x).Pos, (v x).shared j → ¬Matcher.join f ((v x).key j) x y

theorem route (x : X) (i : (v x).Pos) : ∃ y, g.Route f x i y := by
  by_cases e : (v x).shared i
  · obtain ⟨y,h⟩ := Matcher.exists_pair f (show (v x).sends ((v x).key i) from ⟨i,e,rfl⟩)
    obtain ⟨j,_,k⟩ := Matcher.target f h
    exact ⟨y,congrArg Key.src k,fun _ => h,fun a => (a e).elim,fun a => (a e).elim⟩
  by_cases s : one (v x).src
  · let c := (v x).dest i
    let u := ticket i c e rfl
    refine ⟨g.owned x c s u,((g.supply x c s).choose_spec.1 u).1,fun h => (e h).elim,
      ?_,fun _ a => (a s).elim⟩
    rintro _ _ _ rfl
    rfl
  by_cases d : one ((v x).dest i)
  · obtain ⟨y,h⟩ := g.occurs x i
    exact ⟨y,h,fun h => (e h).elim,fun _ h => (s h).elim,fun _ _ k => (k d).elim⟩
  let t := g.plenty d
  obtain ⟨b,h⟩ := g.avoids f x i t
  exact ⟨t.candidate x (g.index x i) b,t.colour _,fun h => (e h).elim,
    fun _ h => (s h).elim,fun _ _ _ => ⟨t,b,rfl,h⟩⟩

def aim (x) (i : (v x).Pos) := (g.route f x i).choose

theorem spec (x) (i : (v x).Pos) : g.Route f x i (g.aim f x i) :=
  (g.route f x i).choose_spec

variable {g f} {x y : X} {i j : (v x).Pos}

theorem Route.no_ask (a : g.Route f x i y) (h : ¬(v x).shared i) (k : one (v x).src) :
    ¬(v y).asks (v x).src := by
  rw [← a.small h k _ rfl]
  exact ((g.supply x _ k).choose_spec.1 _).2

theorem Route.phase (a : g.Route f x i y) (h : ¬(v x).shared i)
    (s : ¬one (v x).src) (d : ¬one ((v x).dest i)) :
    Plenty.phase m v y=(Plenty.phase m v x+1)%3 := by
  obtain ⟨t,b,rfl,_⟩ := a.large h s d
  exact t.pattern ..

end
end ModalDL.Graph.Conditions
