import ModalDL.Direct.Compiler

namespace ModalDL.Direct
open DL
variable {s : Sig} {d : DataMap} {t : Input s}

/-- Each pair of equality or inequality constraints in a same- or
different-individual list can be imposed at the designated point. -/
structure Tie (s : Sig) where
  a : Fin s.names
  same : Bool
  b : Fin s.names

def Tie.inclusion (p : Tie s) : Expr s × Expr s :=
  (.nom (.inl p.a),Term.polarity (.nom (.inl p.b)) p.same)
def Tie.fact (p : Tie s) := Term.conj p.inclusion.1 p.inclusion.2

def withLaws (t : Input s) (ps : List (Tie s)) :=
  {t with sub := t.sub ++ ps.map Tie.inclusion}
def withFacts (t : Input s) (ps : List (Tie s)) :=
  {t with here := t.here ++ ps.map Tie.fact}

theorem Tie.invariant (p : Tie s) (f : Frame s d) (w) :
    eval f p.inclusion.2 f.point ((f.loc f.point).rigid p.a) ↔
    eval f p.inclusion.2 w ((f.loc w).rigid p.a) := by
  have e := S5.rigid f p.b (f.rigid f.point w p.a)
  unfold inclusion
  cases p.same
  · exact not_congr e
  · exact e

theorem Tie.transfer (p : Tie s) (f : Frame s d) :
    (∃ x, eval f p.fact f.point x) ↔
      ∀ w x, eval f p.inclusion.1 w x → eval f p.inclusion.2 w x := by
  constructor
  · rintro ⟨x,l,r⟩ w y e
    change x = (f.loc f.point).rigid p.a at l
    change y = (f.loc w).rigid p.a at e
    subst x y
    exact (p.invariant f w).mp r
  · intro h
    exact ⟨(f.loc f.point).rigid p.a,rfl,h _ _ rfl⟩

theorem tie_models (ps : List (Tie s)) (f : Frame s d) :
    Valid (withLaws t ps) f ↔ Valid (withFacts t ps) f := by
  constructor
  · rintro ⟨g,k⟩
    refine ⟨fun w => ⟨(g w).roles,(g w).datas,fun p hp => (g w).sub p
      (List.mem_append_left _ hp),(g w).keys⟩,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with e|e
    · exact k a e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    exact (p.transfer f).mpr (fun w => (g w).sub _
      (List.mem_append_right _ (List.mem_map_of_mem hp)))
  · rintro ⟨g,k⟩
    refine ⟨fun w => ⟨(g w).roles,(g w).datas,?_,(g w).keys⟩,
      fun a ha => k a (List.mem_append_left _ ha)⟩
    intro a ha
    rcases List.mem_append.mp ha with e|e
    · exact (g w).sub a e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    exact (p.transfer f).mp (k _ (List.mem_append_right _ (List.mem_map_of_mem hp))) w

theorem Fragment.ties (h : Fragment t) (ps : List (Tie s)) : Fragment (withFacts t ps) := by
  refine ⟨h.roles,h.keys,h.laws,?_,h.there⟩
  intro c hc
  rcases List.mem_append.mp hc with a|a
  · exact h.here c a
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
  unfold Tie.fact Tie.inclusion
  cases p.same <;> exact ⟨rfl,rfl⟩

theorem direct_with_ties (h : Fragment t) (ps : List (Tie s)) (d : DataMap) :
    Holds (withLaws t ps) d ↔ Ordinary (reduce (withFacts t ps)) d := by
  rw [← direct (h.ties ps)]
  exact exists_congr fun f => and_congr (tie_models ps f) Iff.rfl

end ModalDL.Direct
