import ModalDL.OWL.Sharing

/-! The finite imports closure has a logical part with necessary laws
and a list of actual assertions. Anonymous witnesses already have
document-scoped identifiers. A key uses the minimum possible NAMED set,
as justified by DL.Key.minimize. -/
namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory} {A B : Type}

inductive Law (s : Sig)
  | sub (c e : Concept s)
  | equivalent (cs : List (Concept s))
  | disjoint (cs : List (Concept s))
  | disjointUnion (i : Nat) (cs : List (Concept s))
  | chain (rs : List (Role s)) (r : Role s)
  | sameRoles (rs : List (Role s))
  | disjointRoles (rs : List (Role s))
  | inverse (r t : Role s)
  | domain (r : Role s) (c : Concept s)
  | range (r : Role s) (c : Concept s)
  | functional (r : Role s)
  | inverseFunctional (r : Role s)
  | reflexive (r : Role s)
  | irreflexive (r : Role s)
  | symmetric (r : Role s)
  | asymmetric (r : Role s)
  | transitive (r : Role s)
  | dataSub (p q : P s)
  | sameData (ps : List (P s))
  | disjointData (ps : List (P s))
  | dataDomain (p : P s) (c : Concept s)
  | dataRange (p : P s) (i : Nat)
  | dataFunctional (p : P s)
  | key (k : Key s (Concept s))
  | same (as : List (Fin s.names))
  | different (as : List (Fin s.names))

inductive Fact (s : Sig)
  | member (a : Person s) (c : Concept s)
  | edge (b : Bool) (a : Person s) (r : Role s) (e : Person s)
  | datum (b : Bool) (a : Person s) (p : P s) (i : Nat)

structure Document (s : Sig) where
  laws : List (Law s) := []
  facts : List (Fact s) := []

def Law.roots : Law s → List (Concept s)
  | .sub a b => [a,b]
  | .equivalent cs | .disjoint cs | .disjointUnion _ cs => cs
  | .domain _ a | .range _ a | .dataDomain _ a => [a]
  | .key k => [k.cls]
  | _ => []

def Fact.roots : Fact s → List (Concept s)
  | .member _ c => [c]
  | _ => []

def Document.roots (o : Document s) :=
  o.laws.flatMap Law.roots ++ o.facts.flatMap Fact.roots

def Functional (r : A → B → Prop) := ∀ x y z, r x y → r x z → y = z

def Law.holds (d : Directory) (f : Frame s d.map) (w : f.World) : Law s → Prop
  | .sub c e => ∀ x, truth d f c w x → truth d f e w x
  | .equivalent cs => cs.Pairwise (fun c e => ∀ x, truth d f c w x ↔ truth d f e w x)
  | .disjoint cs => cs.Pairwise (fun c e => ∀ x, truth d f c w x → ¬truth d f e w x)
  | .disjointUnion i cs =>
      (∀ x, (f.loc w).atom i x ↔ ∃ c ∈ cs, truth d f c w x) ∧
      cs.Pairwise (fun c e => ∀ x, truth d f c w x → ¬truth d f e w x)
  | .chain rs r => ∀ x y, walk (f.loc w).rel rs x y → (f.loc w).rel r x y
  | .sameRoles rs => rs.Pairwise (fun r t => ∀ x y, (f.loc w).rel r x y ↔ (f.loc w).rel t x y)
  | .disjointRoles rs => rs.Pairwise (fun r t => ∀ x y, (f.loc w).rel r x y → ¬(f.loc w).rel t x y)
  | .inverse r t => ∀ x y, (f.loc w).rel r x y ↔ (f.loc w).rel t y x
  | .domain r c => ∀ x y, (f.loc w).rel r x y → truth d f c w x
  | .range r c => ∀ x y, (f.loc w).rel r x y → truth d f c w y
  | .functional r => Functional ((f.loc w).rel r)
  | .inverseFunctional r => Functional (fun x y => (f.loc w).rel r y x)
  | .reflexive r => ∀ x, (f.loc w).rel r x x
  | .irreflexive r => ∀ x, ¬(f.loc w).rel r x x
  | .symmetric r => ∀ x y, (f.loc w).rel r x y → (f.loc w).rel r y x
  | .asymmetric r => ∀ x y, (f.loc w).rel r x y → ¬(f.loc w).rel r y x
  | .transitive r => ∀ x y z, (f.loc w).rel r x y → (f.loc w).rel r y z → (f.loc w).rel r x z
  | .dataSub p q => ∀ x v, (f.loc w).row x p v → (f.loc w).row x q v
  | .sameData ps => ps.Pairwise (fun p q => ∀ x v, (f.loc w).row x p v ↔ (f.loc w).row x q v)
  | .disjointData ps => ps.Pairwise (fun p q => ∀ x v, (f.loc w).row x p v → ¬(f.loc w).row x q v)
  | .dataDomain p c => ∀ x v, (f.loc w).row x p v → truth d f c w x
  | .dataRange p i => ∀ x v, (f.loc w).row x p v → d.mem i v
  | .dataFunctional p => Functional (fun x => (f.loc w).row x p)
  | .key k => k.holds (f.loc w) (fun c x => truth d f c w x)
  | .same as => as.Pairwise (fun a b => (f.loc w).rigid a = (f.loc w).rigid b)
  | .different as => as.Pairwise (fun a b => (f.loc w).rigid a ≠ (f.loc w).rigid b)

def Fact.holds (d : Directory) (f : Frame s d.map) : Fact s → Prop
  | .member a c => truth d f c f.point ((f.loc f.point).name a)
  | .edge b a r e => (f.loc f.point).rel r ((f.loc f.point).name a) ((f.loc f.point).name e) ↔ b = true
  | .datum b a p i => (f.loc f.point).row ((f.loc f.point).name a) p (d.literal i) ↔ b = true

def Document.models (o : Document s) (d : Directory) (f : Frame s d.map) :=
  (∀ w, ∀ l ∈ o.laws, l.holds d f w) ∧ (∀ a ∈ o.facts, a.holds d f)

/-- Generate pairs by position. Distinct positions can have equal values. -/
def pairs (xs : List A) : List (A × A) :=
  (List.finRange xs.length).flatMap fun i =>
    (List.finRange xs.length).flatMap fun j =>
      if i.val < j.val then [(xs.get i,xs.get j)] else []

theorem pairs_iff (xs : List A) (p : A → A → Prop) :
    (∀ z ∈ pairs xs, p z.1 z.2) ↔ xs.Pairwise p := by
  rw [pairs,List.pairwise_iff_getElem]
  simp only [List.forall_mem_flatMap,fin_mem,forall_const]
  constructor
  · intro h i j hi hj lt
    have a := h ⟨i,hi⟩ ⟨j,hj⟩
    rw [if_pos lt] at a
    exact a _ (List.mem_cons_self ..)
  · intro h i j
    split
    · intro z hz
      rw [List.mem_singleton] at hz
      subst z
      exact h _ _ i.isLt j.isLt (by assumption)
    · simp

theorem atMostOne (r : A → B → Prop) :
    (∀ x, ¬Count 2 (r x)) ↔ Functional r := by
  constructor
  · intro h x y z a b
    apply Classical.byContradiction
    intro g
    apply h x
    refine ⟨fun i => if i.val = 0 then y else z,?_,?_⟩
    · intro i
      simp only
      split <;> assumption
    · intro i j e
      apply Fin.ext
      simp only at e
      split at e <;> split at e <;> first | omega | contradiction | exact (g e.symm).elim
  · rintro h x ⟨u,g,t⟩
    have e : (0 : Fin 2) = 1 := t 0 1 (h x _ _ (g 0) (g 1))
    contradiction

end ModalDL.OWL
