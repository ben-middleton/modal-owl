import ModalDL.Direct.Rigid
import ModalDL.OWL.Access

/-! The direct translation on decoded input, before the general-purpose
normalization by global class definitions. An actual assertion can use
a nominal outside a modal operand. Its translation remains an assertion.
Exact cardinalities keep their single filler throughout. -/
namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig}

def allow : Bool → Concept s → Prop
  | b, .oneOf _ => b = true
  | b, .neg c => allow b c
  | b, .both c a | b, .either c a => allow b c ∧ allow b a
  | b, .some r c | b, .only r c | b, .card _ _ r c => r ≠ .top ∧ allow b c
  | b, .value r _ => r ≠ .top ∧ b = true
  | _, .self r => r ≠ .top
  | _, .possible c | _, .necessary c => allow false c
  | _, _ => True

def permitted : Law s → Prop
  | .sub c e => allow false c ∧ allow false e
  | .equivalent cs | .disjoint cs | .disjointUnion _ cs => ∀ c ∈ cs, allow false c
  | .chain w r => r ≠ .top ∧ ∀ a ∈ w, a ≠ .top
  | .sameRoles rs | .disjointRoles rs => ∀ r ∈ rs, r ≠ .top
  | .inverse r t => r ≠ .top ∧ t ≠ .top
  | .domain r c | .range r c => r ≠ .top ∧ allow false c
  | .functional r | .inverseFunctional r | .reflexive r | .irreflexive r
  | .symmetric r | .asymmetric r | .transitive r => r ≠ .top
  | .dataDomain _ c => allow false c
  | .key _ => False
  | _ => True

def actual : Fact s → Prop
  | .member _ c => allow true c
  | .edge _ _ r _ => r ≠ .top
  | .datum .. => True

structure Eligible (o : Document s) (q : Ask s) : Prop where
  laws : ∀ l ∈ o.laws, permitted l
  facts : ∀ a ∈ o.facts, actual a
  operands : ∀ c ∈ q.operands, allow false c

def concept : Concept s → Concept (more s)
  | .top => .top
  | .bot => .bot
  | .atom i => .atom i
  | .oneOf as => .oneOf as
  | .neg c => .neg (concept c)
  | .both c e => .both (concept c) (concept e)
  | .either c e => .either (concept c) (concept e)
  | .some r c => .some (old r) (concept c)
  | .only r c => .only (old r) (concept c)
  | .value r a => .value (old r) a
  | .self r => .self (old r)
  | .card a k r c => .card a k (old r) (concept c)
  | .dataSome p i => .dataSome p i
  | .dataOnly p i => .dataOnly p i
  | .dataValue p i => .dataValue p i
  | .dataCard a k p r => .dataCard a k p r
  | .possible c => .some (fresh s) (concept c)
  | .necessary c => .only (fresh s) (concept c)

def law : Law s → Law (more s)
  | .sub c e => .sub (concept c) (concept e)
  | .equivalent cs => .equivalent (cs.map concept)
  | .disjoint cs => .disjoint (cs.map concept)
  | .disjointUnion i cs => .disjointUnion i (cs.map concept)
  | .chain w r => .chain (w.map old) (old r)
  | .sameRoles rs => .sameRoles (rs.map old)
  | .disjointRoles rs => .disjointRoles (rs.map old)
  | .inverse r t => .inverse (old r) (old t)
  | .domain r c => .domain (old r) (concept c)
  | .range r c => .range (old r) (concept c)
  | .functional r => .functional (old r)
  | .inverseFunctional r => .inverseFunctional (old r)
  | .reflexive r => .reflexive (old r)
  | .irreflexive r => .irreflexive (old r)
  | .symmetric r => .symmetric (old r)
  | .asymmetric r => .asymmetric (old r)
  | .transitive r => .transitive (old r)
  | .dataSub p q => .dataSub p q
  | .sameData ps => .sameData ps
  | .disjointData ps => .disjointData ps
  | .dataDomain p c => .dataDomain p (concept c)
  | .dataRange p i => .dataRange p i
  | .dataFunctional p => .dataFunctional p
  | .key k => .key ⟨concept k.cls,k.obj.map old,k.dat⟩
  | .same as => .same as
  | .different as => .different as

def fact : Fact s → Fact (more s)
  | .member a c => .member a (concept c)
  | .edge b a r y => .edge b a (old r) y
  | .datum b a p i => .datum b a p i

def rules (s : Sig) : List (Law (more s)) :=
  [.reflexive (fresh s),.symmetric (fresh s),.transitive (fresh s)]

def document (o : Document s) : Document (more s) :=
  ⟨rules s ++ o.laws.map law,o.facts.map fact⟩

def question : Ask s → Ask (more s)
  | .consistency => .consistency
  | .satisfiability c => .satisfiability (concept c)
  | .instanceOf a c => .instanceOf a (concept c)
  | .subclass c e => .subclass (concept c) (concept e)

def nonmodal : Concept s → Prop
  | .possible _ | .necessary _ => False
  | _ => True

theorem parts (c : Concept s) : (concept c).parts = c.parts.map concept := by
  induction c <;> simp [Concept.parts,concept, *]

theorem no_modals (c : Concept s) (a) (h : a ∈ (concept c).parts) : nonmodal a := by
  rw [parts] at h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  cases b <;> trivial

theorem law_roots (l : Law s) : (law l).roots = l.roots.map concept := by
  cases l <;> rfl

theorem fact_roots (a : Fact s) : (fact a).roots = a.roots.map concept := by
  cases a <;> rfl

theorem roots (o : Document s) (q : Ask s) :
    (question q).roots (document o) = (q.roots o).map concept := by
  have e : (question q).operands = q.operands.map concept := by cases q <;> rfl
  have b : (rules s).flatMap Law.roots = [] := rfl
  simp [Ask.roots,Document.roots,document,b,law_roots,fact_roots,
    List.flatMap_map,List.map_flatMap,Function.comp_def,e]

theorem nonmodal_output (o : Document s) (q : Ask s) :
    ∀ a ∈ (question q).tab (document o), nonmodal a := by
  simp only [Ask.tab,OWL.pool,roots,List.forall_mem_flatMap,List.forall_mem_map]
  exact fun c _ => no_modals c

end ModalDL.Direct.Surface
