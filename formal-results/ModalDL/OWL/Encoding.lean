import ModalDL.OWL.Questions

/-! Original tree encodings. No generated predicate names or
expansions of class definitions are included in the source size. -/
namespace ModalDL.OWL.Code
open DL Time D
variable {s : Sig}

def compare : Comparison → D
  | .minimum => num 0
  | .maximum => num 1
  | .exact => num 2

def concept : Concept s → D
  | .top => Enc.leaf 0
  | .bot => Enc.leaf 12
  | .atom i => Enc.leaf 1 (num i)
  | .oneOf xs => Enc.leaf 3 (seq Enc.person xs)
  | .neg c => Enc.unary 4 (num 0) (concept c)
  | .both a b => node (tag 5) (concept a) (concept b)
  | .either a b => node (tag 14) (concept a) (concept b)
  | .some r c => Enc.unary 6 (Enc.role r) (concept c)
  | .only r c => Enc.unary 15 (Enc.role r) (concept c)
  | .value r i => Enc.leaf 13 (pair (Enc.role r) (Enc.person i))
  | .self r => Enc.leaf 8 (Enc.role r)
  | .card a k r c => Enc.unary 7 (pair (compare a) (pair (num k) (Enc.role r))) (concept c)
  | .dataSome p i => Enc.leaf 16 (pair (Enc.prop p) (num i))
  | .dataOnly p i => Enc.leaf 17 (pair (Enc.prop p) (num i))
  | .dataValue p i => Enc.leaf 18 (pair (Enc.prop p) (num i))
  | .dataCard a k p r => Enc.leaf 19 (pair (compare a) (pair (num k) (pair (Enc.prop p) (num r.index))))
  | .possible c => Enc.unary 10 (num 0) (concept c)
  | .necessary c => Enc.unary 11 (num 0) (concept c)

theorem seq_inj {A} (f : A → D) (h : ∀ a b, f a = f b ↔ a = b) (l r) :
    seq f l = seq f r ↔ l = r := by
  induction l generalizing r <;> cases r <;> simp [seq,h, *]

theorem range_inj (a b : Range) : a.index = b.index ↔ a = b := by
  exact ⟨fun h => by simpa [Range.read_index] using congrArg Range.read h,congrArg Range.index⟩

theorem cmp_inj (a b) : compare a = compare b ↔ a = b := by
  cases a <;> cases b <;> simp [compare]

set_option maxHeartbeats 800000 in
theorem concept_inj (a b : Concept s) : concept a = concept b ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp [concept,Enc.leaf,Enc.unary,node,tag,cmp_inj,range_inj,and_assoc,
      seq_inj Enc.person Enc.person_inj, *]

def payload : Law s → D
  | .sub _ _ => tag 0
  | .equivalent _ => tag 1
  | .disjoint _ => tag 2
  | .disjointUnion i _ => tag 3 (num i)
  | .chain w r => tag 4 (pair (seq Enc.role w) (Enc.role r))
  | .sameRoles rs => tag 5 (seq Enc.role rs)
  | .disjointRoles rs => tag 6 (seq Enc.role rs)
  | .inverse r u => tag 7 (pair (Enc.role r) (Enc.role u))
  | .domain r _ => tag 8 (Enc.role r)
  | .range r _ => tag 9 (Enc.role r)
  | .functional r => tag 10 (Enc.role r)
  | .inverseFunctional r => tag 11 (Enc.role r)
  | .reflexive r => tag 12 (Enc.role r)
  | .irreflexive r => tag 13 (Enc.role r)
  | .symmetric r => tag 14 (Enc.role r)
  | .asymmetric r => tag 15 (Enc.role r)
  | .transitive r => tag 16 (Enc.role r)
  | .dataSub p q => tag 17 (pair (Enc.prop p) (Enc.prop q))
  | .sameData ps => tag 18 (seq Enc.prop ps)
  | .disjointData ps => tag 19 (seq Enc.prop ps)
  | .dataDomain p _ => tag 20 (Enc.prop p)
  | .dataRange p i => tag 21 (pair (Enc.prop p) (num i))
  | .dataFunctional p => tag 22 (Enc.prop p)
  | .key k => tag 23 (pair (seq Enc.role k.obj) (seq Enc.prop k.dat))
  | .same xs => tag 24 (seq Enc.fin xs)
  | .different xs => tag 25 (seq Enc.fin xs)

def law (l : Law s) := pair (payload l) (seq concept l.roots)

def assertion : Fact s → D
  | .member a _ => tag 0 (Enc.person a)
  | .edge b a r y => tag 1 (pair (switch b) (pair (Enc.person a) (pair (Enc.role r) (Enc.person y))))
  | .datum b a p i => tag 2 (pair (switch b) (pair (Enc.person a) (pair (Enc.prop p) (num i))))

def fact (a : Fact s) := pair (assertion a) (seq concept a.roots)
def document (o : Document s) := pair (Enc.sig s) (pair (seq law o.laws) (seq fact o.facts))

def question : Ask s → D
  | .consistency => .num 0
  | .satisfiability c => concept c
  | .instanceOf a c => pair (Enc.fin a) (concept c)
  | .subclass a b => pair (concept a) (concept b)

end ModalDL.OWL.Code
