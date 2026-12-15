import ModalEL.ConstantDomain
import ModalEL.Datatypes

/-! Appendix A. Check the two fragments, the identifiers and the cost
of the explicitly generated OWL expression trees. -/

namespace ModalEL.ConstantDomain
variable {v : Vocabulary} {n m : Nat}

/-- Literal occurrences count with multiplicity. The input lists the variables
and clauses, using consecutive indices for each. -/
def occurrences (φ : CNF n m) :=
  ((List.finRange m).map fun j => (φ.get j).length).sum

/-- Count the two extra nodes per statement in OWLSource.nodes, one for
the core axiom constructor and one for the axiom list. -/
private def cost : List (Statement v) → Nat
  | [] => 0
  | s :: ss => s.nodes + 2 + cost ss

private theorem cost_append (xs ys : List (Statement v)) :
    cost (xs ++ ys) = cost xs + cost ys := by
  induction xs <;> simp [cost, *, Nat.add_assoc]

private theorem size_core (xs : List (Statement v)) :
    ((xs.map OWLAxiom.core).map OWLAxiom.nodes).sum +
      (xs.map OWLAxiom.core).length = cost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, OWLAxiom.nodes]
    omega

private theorem size_query (js : List (Fin m)) :
    (allClauses (v := v) js).nodes = 1 + 3*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [allClauses, Expr.nodes, clause, ih, List.length_cons]
    omega

private theorem size_steps (is : List (Fin n)) :
    cost (v := v) (is.flatMap fun i => [step i false, step i true]) = 16*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, cost_append, ih, List.length_cons]
    simp only [cost, step, Statement.nodes, Expr.nodes, stage, bit]
    omega

private theorem size_bits (is : List (Fin n)) :
    cost ((is.flatMap fun i => [bit i false, bit i true]).map provide) = 22*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.map_append, cost_append, ih, List.length_cons]
    simp only [List.map_cons, List.map_nil, cost, provide, Statement.nodes, Expr.nodes, bit, a]
    omega

private def markSize : Fragment → Nat
  | .universal => 10
  | .nominal => 12

private theorem size_marks (p : Fragment) (φ : CNF n m) (js : List (Fin m)) :
    cost (js.flatMap fun j => (φ.get j).map (mark p j)) =
      markSize p * (js.map fun j => (φ.get j).length).sum := by
  have per (j : Fin m) (ls : List (Lit n)) :
      cost (ls.map (mark p j)) = markSize p * ls.length := by
    induction ls with
    | nil => simp [cost]
    | cons l ls ih =>
      simp only [List.map_cons, cost, List.length_cons, ih]
      cases p <;> simp only [mark, Statement.nodes, test, Expr.nodes, bit, clause, leaf,
        markSize] <;> omega
  induction js with
  | nil => simp [cost]
  | cons j js ih =>
    simp only [List.flatMap_cons, cost_append, ih, per, List.map_cons, List.sum_cons, Nat.mul_add]

def size (p : Fragment) (n m t : Nat) :=
  match p with
  | .universal => 17 + 16*n + 3*m + 10*t
  | .nominal => 51 + 38*n + 9*m + 12*t

theorem linear_size (p : Fragment) (φ : CNF n m) :
    (encode p φ).nodes = size p n m (occurrences φ) := by
  simp only [encode, OWLSource.nodes, stage, goal, Expr.nodes]
  rw [Nat.add_assoc (1+1), size_core, cost_append]
  simp only [laws, cost, cost_append, size_steps, size_marks, List.length_finRange]
  cases p <;> simp only [extra, fillers, List.map_cons, cost, size_bits] <;>
    simp only [link, provide, Statement.nodes, test, Expr.nodes, size_query, a,
      stage, goal, leaf, List.length_finRange, markSize, Fragment.vocab, size,
      occurrences] <;> omega

/-- Every class index is small. The universal fragment uses only U, and
the nominal fragment admits one name and only the ordinary property r. -/
def allowed (p : Fragment) (limit : Nat) : Expr p.vocab → Prop
  | .top => True
  | .atom i => i ≤ limit
  | .nom _ => p = .nominal
  | .conj c e => allowed p limit c ∧ allowed p limit e
  | .diamond c => allowed p limit c
  | .someR s c => s = (match p with | .universal => .top | .nominal => r) ∧ allowed p limit c
  | _ => False

def inclusion (p : Fragment) (limit : Nat) : OWLAxiom p.vocab → Prop
  | .core (.sub c e) => allowed p limit c ∧ allowed p limit e
  | _ => False

theorem allowed_syntax (p : Fragment) (φ : CNF n m) :
    (encode p φ).lhs = .atom 2 ∧ (encode p φ).rhs = .atom 0 ∧
    ∀ k ∈ (encode p φ).axioms, inclusion p (4*(n+m)+2) k := by
  have query (q : Fragment) (js : List (Fin m)) :
      allowed q (4*(n+m)+2) (allClauses js) := by
    induction js with
    | nil => trivial
    | cons j js ih =>
      simp only [allClauses, allowed, clause, ih, and_true]
      omega
  refine ⟨rfl, rfl, ?_⟩
  cases p <;> simp only [encode, laws, extra, fillers, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map,
    List.not_mem_nil, false_implies, implies_true, and_true, mem_indices,
    true_implies, link, provide, step, mark, stage, goal, test, bit, leaf,
    clause, a, inclusion, allowed, query]
  all_goals simp
  all_goals repeat' first | apply And.intro | intro h | omega

private theorem normalized (p : Fragment) (φ : CNF n m) :
    (encode p φ).normalize.axioms = extra p n m ++ laws p φ := by
  change ((extra p n m ++ laws p φ).map OWLAxiom.core).flatMap OWLAxiom.normalize = _
  generalize extra p n m ++ laws p φ = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem range_checks (p : Fragment) (φ : CNF n m) :
    (encode p φ).normalize.rangeOK ∧ (encode p φ).normalize.expandedRangeOK := by
  constructor
  · intro pre last sup c _ h
    cases p <;> simp [normalized, extra, laws, link, provide, step, mark] at h
  · intro pre last sup c _ h
    cases p <;> simp [expandedChains, normalized, extra, laws, link, provide, step, mark] at h

/-- No input literals or proxy slots are needed in either vocabulary. -/
def data (p : Fragment) : DataMap (p.vocab.sig 0) :=
  canonicalMap _ fun _ => .all

/-- The two polynomial-size reductions, with explicit inputs and a fixed
datatype interpretation. The equivalence also holds for every admissible
map by constant_iff_sat. The NP-hardness of CNF-SAT is used in the paper. -/
theorem reductions (φ : CNF n m) :
    (ConstantEntails (encode .universal φ) (data .universal) ↔ Sat φ) ∧
    (ConstantEntails (encode .nominal φ) (data .nominal) ↔ Sat φ) ∧
    (encode .universal φ).nodes = 17 + 16*n + 3*m + 10*occurrences φ ∧
    (encode .nominal φ).nodes = 51 + 38*n + 9*m + 12*occurrences φ :=
  ⟨constant_iff_sat _ _ _, constant_iff_sat _ _ _, linear_size _ _, linear_size _ _⟩

end ModalEL.ConstantDomain
