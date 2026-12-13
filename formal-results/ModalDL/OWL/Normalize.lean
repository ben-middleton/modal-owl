import ModalDL.OWL.Axioms

/-! Expansion of laws and point assertions. Both directions of an
equivalence, and all pairs in disjointness, are retained. -/
namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory}

namespace Law

def roleEq (r u : Role s) : List (RoleLaw s) := [.incl [r] u,.incl [u] r]

def roles : Law s → List (RoleLaw s)
  | .chain w r => [.incl w r]
  | .sameRoles rs => (pairs rs).flatMap fun z => roleEq z.1 z.2
  | .disjointRoles rs => (pairs rs).map fun z => .apart z.1 z.2
  | .inverse r u => roleEq r u.inv
  | .reflexive r => [.incl [] r]
  | .symmetric r => [.incl [r] r.inv]
  | .asymmetric r => [.apart r r.inv]
  | .transitive r => [.incl [r,r] r]
  | _ => []

def datas : Law s → List (DataLaw s)
  | .dataSub p q => [.sub p q]
  | .sameData ps => (pairs ps).flatMap fun z => [.sub z.1 z.2,.sub z.2 z.1]
  | .disjointData ps => (pairs ps).map fun z => .apart z.1 z.2
  | .dataRange p i => [.range p (Range.pos i).index]
  | _ => []

def eqv (c e : Expr s) := [(c,e),(e,c)]
def apart (t : Table s) (cs : List (Concept s)) :=
  (pairs cs).map fun z => (ref t z.1,Term.neg (ref t z.2))

def rigid (a : Fin s.names) : Expr s := .nom (.inl a)
def func (r : Role s) : Expr s × Expr s := (.top,.neg (.ge 2 r .top))

def inclusions (t : Table s) : Law s → List (Expr s × Expr s)
  | .sub c e => [(ref t c,ref t e)]
  | .equivalent cs => (pairs cs).flatMap fun z => eqv (ref t z.1) (ref t z.2)
  | .disjoint cs => apart t cs
  | .disjointUnion i cs =>
      eqv (.atom (original i)) (union (cs.map (ref t))) ++ apart t cs
  | .domain r c => [(.ex r .top,ref t c)]
  | .range r c => [(.top,.only r (ref t c))]
  | .functional r => [func r]
  | .inverseFunctional r => [func r.inv]
  | .irreflexive r => [(.top,.neg (.self r))]
  | .dataDomain p c => [(data p .all,ref t c)]
  | .dataFunctional p => [(.top,.neg (data p .all 2))]
  | .same as => (pairs as).map fun z => (rigid z.1,rigid z.2)
  | .different as => (pairs as).map fun z => (rigid z.1,.neg (rigid z.2))
  | _ => []

def keys (t : Table s) : Law s → List (Key s (Expr s))
  | .key k => [k.map (ref t)]
  | _ => []

def satisfied {dm} (f : Frame s dm) (w : f.World) (t : Table s) (l : Law s) :=
  (∀ r ∈ l.roles, r.holds (f.loc w).rel) ∧
  (∀ a ∈ l.datas, ∀ x, a.holds dm ((f.loc w).row x)) ∧
  (∀ p ∈ l.inclusions t, ∀ x, eval f p.1 w x → eval f p.2 w x) ∧
  (∀ k ∈ l.keys t, k.holds (f.loc w) (view f w))

end Law

def Fact.actual (t : Table s) : Fact s → Expr s
  | .member a c => .conj (.nom a) (ref t c)
  | .edge b a r e => .conj (.nom a) ((Term.ex r (.nom e)).polarity b)
  | .datum b a p i => .conj (.nom a) ((data p (.point i)).polarity b)

theorem Fact.correct {f : Frame s d.map} {u v : Valuation f} {t : Table s} (a : Fact s)
    (h : ∀ c ∈ a.roots, Matches (d:=d) (f:=f) u v (ref t) c) :
    (∃ x, eval (assign f v) (a.actual t) f.point x) ↔ a.holds d (assign f u) := by
  cases a with
  | member i c =>
    simp only [actual,eval,exists_eq_left]
    exact h c (by simp [roots]) _ _
  | edge b a r e =>
    cases b <;> simp [actual,holds,Term.polarity,eval,assign,Local.rel]
  | datum b a p i =>
    cases b <;> simp [actual,holds,Term.polarity,eval,eval_value,assign]

namespace Document

def normalize (o : Document s) (t : Table s) : Ontology s where
  input :=
    { roles := o.laws.flatMap Law.roles
      datas := o.laws.flatMap Law.datas
      sub := definitions t ++ o.laws.flatMap (Law.inclusions t)
      keys := o.laws.flatMap (Law.keys t)
      here := o.facts.map (Fact.actual t) }
  noGoal := rfl

theorem split {dm} (o : Document s) (t : Table s) (f : Frame s dm) :
    Valid (o.normalize t).input f ↔ Defined f t ∧
      (∀ w, ∀ l ∈ o.laws, l.satisfied f w t) ∧
      (∀ a ∈ o.facts, ∃ x, eval f (a.actual t) f.point x) := by
  have fact : Required (view f f.point) (o.normalize t).input.here ↔
      ∀ a ∈ o.facts, ∃ x, eval f (a.actual t) f.point x := by
    simp only [normalize,Required,view,List.forall_mem_map]
  rw [Valid,fact]
  constructor
  · rintro ⟨all,g⟩
    refine ⟨fun w p hp => (all w).sub p (List.mem_append_left _ hp),?_,g⟩
    intro w l hl
    exact ⟨fun _ ha => (all w).roles _ (List.mem_flatMap.mpr ⟨l,hl,ha⟩),
      fun _ ha x => (all w).datas x _ (List.mem_flatMap.mpr ⟨l,hl,ha⟩),
      fun _ ha => (all w).sub _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,ha⟩)),
      fun _ ha => (all w).keys _ (List.mem_flatMap.mpr ⟨l,hl,ha⟩)⟩
  · rintro ⟨z,all,g⟩
    refine ⟨fun w => ?_,g⟩
    constructor
    · intro r hr
      obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp hr
      exact (all w l hl).1 r e
    · intro x a ha
      obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp ha
      exact (all w l hl).2.1 a e x
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact z w p h
      · obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp h
        exact (all w l hl).2.2.1 p e
    · intro k hk
      obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp hk
      exact (all w l hl).2.2.2 k e

end Document
end ModalDL.OWL
