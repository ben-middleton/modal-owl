import ModalEL.Presence

/-!
# Constant domains and S4 possibility

Appendix A. Two encodings of CNF satisfiability as one atomic subsumption.
Both use the public OWL semantics. Only the restriction on live objects
changes. The universal-role encoding has no names, while the second uses
one nominal and one ordinary role. The assignment argument is shared.
-/

namespace ModalEL.ConstantDomain
open Presence

/-- All worlds accessible from the evaluation point have the same live
identities. Slots for absent objects do not count towards the domain. -/
def Constant {v : Vocabulary} {k d} (f : Frame (v.sig k) d) (w : f.World) :=
  ∀ u t, f.acc w u → f.acc w t → ∀ x, live f u x →
    ∃ y, live f t y ∧ f.place u x = f.place t y

/-- `Presence.Entails` for necessary subsumption restricted to constant domains. -/
def ConstantEntails {v : Vocabulary} {k} (o : OWLSource v) (d : DataMap (v.sig k)) :=
  ∀ (f : Frame _ d) w, Constant f w → Models o.axioms f w →
    Pointed.Scope.necessary.atWorld f w (fun u => ∀ x, eval f o.lhs u x → eval f o.rhs u x)

abbrev Assignment (n : Nat) := Fin n → Bool
abbrev Lit (n : Nat) := Fin n × Bool
abbrev CNF (n m : Nat) := Vector (List (Lit n)) m

variable {n m : Nat} {v : Vocabulary}

/-- The sign is the value of the variable that makes the literal true. -/
def hit (φ : CNF n m) (σ : Assignment n) (j : Fin m) :=
  ∃ i, (i, σ i) ∈ φ.get j

def Sat (φ : CNF n m) := ∃ σ, ∀ j, hit φ σ j

inductive Fragment where
  | universal
  | nominal

def Fragment.vocab : Fragment → Vocabulary
  | .universal => ⟨0, 0, 0⟩
  | .nominal => ⟨1, 0, 0⟩

def goal : Expr v := .atom 0
def leaf : Expr v := .atom 1
def stage (i : Nat) : Expr v := .atom (4*i + 2)
def bit (i : Fin n) (b : Bool) : Expr v := .atom (4*i.val + 3 + b.toNat)
def clause (j : Fin m) : Expr v := .atom (4*j.val + 5)

def allClauses : List (Fin m) → Expr v
  | [] => .top
  | j :: js => .conj (.diamond (clause j)) (allClauses js)

/-- The common object a provides a two-step path from every object to a
member of C whenever C is nonempty. Only the nominal fragment uses it. -/
def a : Expr Fragment.nominal.vocab := .nom (.inl (0 : Fin 1))
def r : Role := .named 0
def link : Statement Fragment.nominal.vocab := .sub .top (.someR r a)
def provide (c : Expr Fragment.nominal.vocab) : Statement Fragment.nominal.vocab :=
  .sub c (.someR r (.conj a (.someR r c)))

def test (p : Fragment) (c : Expr p.vocab) : Expr p.vocab :=
  match p with
  | .universal => .someR .top c
  | .nominal => .someR r (.someR r c)

def fillers (n m : Nat) : List (Expr v) :=
  leaf :: allClauses (List.finRange m) ::
  (List.finRange n).flatMap fun i => [bit i false, bit i true]

def extra (p : Fragment) (n m : Nat) : List (Statement p.vocab) :=
  match p with
  | .universal => []
  | .nominal => link :: (fillers n m).map provide

def step (i : Fin n) (b : Bool) : Statement v :=
  .sub (stage i.val) (.diamond (.conj (stage (i.val + 1)) (bit i b)))

def mark (p : Fragment) (j : Fin m) (l : Lit n) : Statement p.vocab :=
  .sub (.conj (test p (bit l.1 l.2)) (.diamond leaf)) (clause j)

def laws (p : Fragment) (φ : CNF n m) : List (Statement p.vocab) :=
  .sub (stage n) (test p leaf) ::
  .sub (test p (allClauses (List.finRange m))) goal ::
  (((List.finRange n).flatMap fun i => [step i false, step i true]) ++
   ((List.finRange m).flatMap fun j => (φ.get j).map (mark p j)))

def encode (p : Fragment) (φ : CNF n m) : OWLSource p.vocab where
  axioms := (extra p n m ++ laws p φ).map OWLAxiom.core
  lhs := stage 0
  rhs := goal

section Semantics
variable {k : Nat} {d : DataMap (v.sig k)} (f : Frame (v.sig k) d)

theorem all_iff (js : List (Fin m)) (w x) :
    eval f (allClauses js) w x ↔
    live f w x ∧ ∀ j ∈ js, eval f (.diamond (clause j)) w x := by
  induction js with
  | nil => simp [allClauses, eval]
  | cons j js ih =>
    simp only [allClauses, eval, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

/-- The common meaning of the laws after interpreting a test as nonemptiness. -/
structure Rules (φ : CNF n m) (w : f.World) : Prop where
  choose : ∀ (i : Fin n) b, law f w (step i b)
  last : ∀ x, eval f (stage n) w x → ∃ y, eval f leaf w y
  tag : ∀ j l, l ∈ φ.get j → (∃ z, eval f (bit l.1 l.2) w z) →
    ∀ x, eval f (.diamond leaf) w x → eval f (clause j) w x
  finish : (∃ y, eval f (allClauses (List.finRange m)) w y) →
    ∀ x, live f w x → eval f goal w x

end Semantics

variable {k : Nat} (p : Fragment) {d : DataMap (p.vocab.sig k)}
  (f : Frame (p.vocab.sig k) d)

def Supports (n m : Nat) (w : f.World) :=
  ∀ s ∈ extra p n m, law f w s

/-- Both kinds of test express the existence of a local member of C.
In the nominal case both occurrences of the nominal select the same object. -/
theorem test_iff (c : Expr p.vocab) (hc : c ∈ fillers n m) (w x)
    (aux : Supports p f n m w) :
    eval f (test p c) w x ↔ live f w x ∧ ∃ y, eval f c w y := by
  cases p with
  | universal => simp [test, eval, Local.rel]
  | nominal =>
    have every := aux link (List.mem_cons_self ..)
    have some := aux (provide c) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
    constructor
    · rintro ⟨hx, _, _, _, y, _, hy⟩
      exact ⟨hx, y, hy⟩
    · rintro ⟨hx, y, hy⟩
      obtain ⟨_, u, xu, hu, eu⟩ := every x hx
      obtain ⟨_, v, _, ⟨_, ev⟩, _, z, vz, hz⟩ := some y hy
      have eq : u = v := Eq.trans eu (Eq.symm ev)
      exact ⟨hx, u, xu, hu, z, eq.symm ▸ vz, hz⟩

private theorem rules_iff (φ : CNF n m) (w) (aux : Supports p f n m w) :
    (∀ s ∈ laws p φ, law f w s) ↔ Rules f φ w := by
  have last := test_iff p f leaf (n := n) (m := m) (List.mem_cons_self ..) w
  have finish := test_iff p f (allClauses (List.finRange m)) (n := n) (m := m)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) w
  have bits (i : Fin n) b (x) := test_iff p f (bit i b) (n := n) (m := m)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i, mem_indices i, by cases b <;> simp⟩))) w x aux
  simp only [laws, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_flatMap, List.forall_mem_map, List.not_mem_nil, false_implies,
    implies_true, and_true, mem_indices, true_implies]
  constructor
  · rintro ⟨atEnd, accept, choices, tags⟩
    constructor
    · intro i b
      cases b
      · exact (choices i).1
      · exact (choices i).2
    · exact fun x hx => ((last x aux).mp (atEnd x hx)).2
    · intro j l hl found x hx
      exact tags j l hl x ⟨(bits _ _ x).mpr ⟨hx.1, found⟩, hx⟩
    · exact fun found x hx => accept x ((finish x aux).mpr ⟨hx, found⟩)
  · intro h
    refine ⟨fun x hx => (last x aux).mpr ⟨hx.1, h.last x hx⟩, ?_,
      fun i => ⟨h.choose i false, h.choose i true⟩, ?_⟩
    · intro x hx
      obtain ⟨liveX, found⟩ := (finish x aux).mp hx
      exact h.finish found x liveX
    · rintro j l hl x ⟨hb, hx⟩
      exact h.tag j l hl ((bits _ _ x).mp hb).2 x hx

theorem models_iff (φ : CNF n m) (w) :
    Models (encode p φ).axioms f w ↔ Domains f w ∧
      ∀ u, f.acc w u → Supports p f n m u ∧ Rules f φ u := by
  simp only [Models, encode, List.forall_mem_map, Presence.holds, OWLAxiom.normalize,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    List.forall_mem_append]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ex, main⟩ u wu
    have aux : Supports p f n m u := fun s hs => ex s hs u wu
    exact ⟨aux, (rules_iff p f φ u aux).mp fun s hs => main s hs u wu⟩
  · intro h
    exact ⟨fun s hs u wu => (h u wu).1 s hs, fun s hs u wu =>
      (rules_iff p f φ u (h u wu).1).mpr (h u wu).2 s hs⟩

section Paths
variable {v : Vocabulary} {e : DataMap (v.sig k)} (g : Frame (v.sig k) e)

/-- Follow any assignment. A world recording each earlier choice lies
between the start and the endpoint. The worlds need not be distinct. -/
private theorem path_for (φ : CNF n m) (σ : Assignment n) (w x)
    (rules : ∀ u, g.acc w u → Rules g φ u) (start : eval g (stage 0) w x)
    (t : Nat) (ht : t ≤ n) :
    ∃ u, g.acc w u ∧ (∃ y, eval g (stage t) u y) ∧
      ∀ i : Fin n, i.val < t →
        ∃ v, g.acc w v ∧ g.acc v u ∧ ∃ z, eval g (bit i (σ i)) v z := by
  induction t with
  | zero => exact ⟨w, g.refl w, ⟨x, start⟩, fun i hi => by omega⟩
  | succ t ih =>
    let i : Fin n := ⟨t, ht⟩
    obtain ⟨u, wu, ⟨y, hy⟩, earlier⟩ := ih (by omega)
    obtain ⟨_, v, uv, z, _, hz, hb⟩ := (rules u wu).choose i (σ i) y hy
    have wv := g.trans wu uv
    refine ⟨v, wv, ⟨z, hz⟩, ?_⟩
    intro j hj
    by_cases h : j.val < t
    · obtain ⟨b, wb, bu, bitAt⟩ := earlier j h
      exact ⟨b, wb, g.trans bu uv, bitAt⟩
    · have ji : j = i := Fin.ext (by simp only [i]; omega)
      subst j
      exact ⟨v, wv, g.refl v, z, hb⟩

end Paths

/-- The endpoint supplies one leaf witness. Constancy makes that same object
available at the start and at each choice satisfying a clause. -/
theorem sat_entails (φ : CNF n m) (sat : Sat φ) :
    ConstantEntails (encode p φ) d := by
  intro g w same model u wu x hx
  obtain ⟨σ, ok⟩ := sat
  have rules (t) (ut : g.acc u t) :=
    (((models_iff p g φ w).mp model).2 t (g.trans wu ut)).2
  obtain ⟨v, uv, ⟨y, hy⟩, earlier⟩ := path_for g φ σ u x rules hx n (Nat.le_refl _)
  obtain ⟨z, hz⟩ := (rules v uv).last y hy
  have wv := g.trans wu uv
  obtain ⟨z₀, live₀, e₀⟩ := same v u wv wu z hz.1
  apply (rules u (g.refl u)).finish _ x hx.1
  refine ⟨z₀, (all_iff g _ u z₀).mpr ⟨live₀, ?_⟩⟩
  intro j _
  obtain ⟨i, lit⟩ := ok j
  obtain ⟨t, ut, tv, choice⟩ := earlier i i.isLt
  obtain ⟨zᵢ, liveᵢ, eᵢ⟩ := same v t wv (g.trans wu ut) z hz.1
  exact ⟨live₀, t, ut, zᵢ, e₀.symm.trans eᵢ,
    (rules t ut).tag j _ lit choice zᵢ ⟨liveᵢ, v, tv, z, eᵢ.symm, hz⟩⟩

/-! A finite model for the converse and for the varying-domain counterexample.
A world records a prefix of a total assignment. Copies with identical prefixes
see one another. `none` is the object making the choices. `some σ` is the
unique witness for assignment σ. -/
namespace Prefix

structure World (n : Nat) where
  depth : Nat
  bound : depth ≤ n
  bits : Assignment n

def root (n : Nat) : World n := ⟨0, Nat.zero_le _, fun _ => false⟩

def extendsPath (w u : World n) : Prop :=
  w.depth ≤ u.depth ∧ ∀ i : Fin n, i.val < w.depth → w.bits i = u.bits i

def visible (fixed : Bool) (w : World n) (x : Option (Assignment n)) : Prop :=
  fixed = true ∨ x = none ∨ (w.depth = n ∧ x = some w.bits)

/-- The goal is a world-wide fact. With no clauses, any live object suffices. -/
def success (φ : CNF n m) (fixed : Bool) (w : World n) :=
  ∃ σ, (m = 0 ∨ visible fixed w (some σ)) ∧ ∀ j, hit φ σ j

def labels (φ : CNF n m) (fixed : Bool) (w : World n) (i : Nat) (x : Option (Assignment n)) :=
  (i = 0 ∧ success φ fixed w) ∨
  (i = 1 ∧ w.depth = n ∧ x = some w.bits) ∨
  (i = 4*w.depth + 2 ∧ x = none) ∨
  (∃ j : Fin n, i = 4*j.val + 3 + (w.bits j).toNat ∧ j.val < w.depth) ∨
  (∃ j : Fin m, i = 4*j.val + 5 ∧ ∃ σ, x = some σ ∧ hit φ σ j)

/-- In the second fragment the name denotes the object making the choices
and the ordinary role includes every pair of live objects. -/
def model (φ : CNF n m) (fixed : Bool) (d : DataMap (p.vocab.sig k)) : Frame _ d where
  World := World n
  nonempty := ⟨root n⟩
  Object := Option (Assignment n)
  loc w := {
    Obj := Option (Assignment n)
    name := fun _ => none
    named := fun x => x = none
    named_ok := fun _ => rfl
    atom := fun
      | 0 => visible fixed w
      | i + 1 => labels φ fixed w (i / 2)
    op := fun _ _ _ => True
    dp := fun _ _ _ => False
    proxy := fun _ _ => False }
  inhabited := fun _ => ⟨none⟩
  place := fun _ x => x
  inj := fun _ => id
  rigid := fun _ _ _ => rfl
  acc := extendsPath
  refl := fun _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  trans := fun h g => ⟨Nat.le_trans h.1 g.1,
    fun i hi => (h.2 i hi).trans (g.2 i (Nat.lt_of_lt_of_le hi h.1))⟩

variable (φ : CNF n m) (fixed : Bool) (d : DataMap (p.vocab.sig k))

theorem constant (w) : Constant (model p φ true d) w :=
  fun _ _ _ _ x _ => ⟨x, Or.inl rfl, rfl⟩

private theorem atom_iff (i w x) :
    eval (model p φ fixed d) (.atom i) w x ↔
    visible fixed w x ∧ labels φ fixed w i x := by
  change visible fixed w x ∧ labels φ fixed w (2*i / 2) x ↔ _
  rw [show 2*i / 2 = i by omega]

private theorem bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem at_stage {t w x} (h : eval (model p φ fixed d) (stage t) w x) :
    w.depth = t ∧ x = none := by
  rcases ((atom_iff p φ fixed d _ _ _).mp h).2 with h | h | h | ⟨i, e, _⟩ | ⟨j, e, _⟩
  · omega
  · omega
  · exact ⟨by omega, h.2⟩
  · have := bound (w.bits i)
    omega
  · omega

private theorem at_bit {w x} {i : Fin n} {b : Bool}
    (h : eval (model p φ fixed d) (bit i b) w x) :
    i.val < w.depth ∧ w.bits i = b := by
  have := bound b
  rcases ((atom_iff p φ fixed d _ _ _).mp h).2 with h | h | h | ⟨i', e, hi'⟩ | ⟨j, e, _⟩
  · omega
  · omega
  · omega
  · have := bound (w.bits i')
    have eq : i' = i := Fin.ext (by omega)
    subst i'
    exact ⟨hi', by cases b <;> cases hv : w.bits i <;> simp_all [Bool.toNat]⟩
  · omega

private theorem at_leaf {w x} (h : eval (model p φ fixed d) leaf w x) :
    x = some w.bits := by
  rcases ((atom_iff p φ fixed d _ _ _).mp h).2 with h | h | h | ⟨i, e, _⟩ | ⟨j, e, _⟩
  · omega
  · exact h.2.2
  all_goals omega

private theorem at_clause {w x} {j : Fin m}
    (h : eval (model p φ fixed d) (clause j) w x) : ∃ σ, x = some σ ∧ hit φ σ j := by
  rcases ((atom_iff p φ fixed d _ _ _).mp h).2 with h | h | h | ⟨i, e, _⟩ | ⟨j', e, h⟩
  · omega
  · omega
  · omega
  · have := bound (w.bits i)
    omega
  · have eq : j' = j := Fin.ext (by omega)
    subst j'
    exact h

private theorem at_goal {w x} (h : eval (model p φ fixed d) goal w x) :
    success φ fixed w := by
  rcases ((atom_iff p φ fixed d _ _ _).mp h).2 with h | h | h | ⟨i, e, _⟩ | ⟨j, e, _⟩
  · exact h.2
  all_goals omega

private theorem supports (w) : Supports p (model p φ fixed d) n m w := by
  cases p with
  | universal => simp [Supports, extra]
  | nominal =>
    let g := model .nominal φ fixed d
    have h : eval g a w none := ⟨Or.inr (Or.inl rfl), rfl⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact fun _ hx => ⟨hx, none, trivial, h⟩
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
    exact fun x hx => ⟨exists_here g c w x hx, none, trivial, h, h.1, x, trivial, hx⟩

/-- Clause labels seen on a single object all refer to the same assignment.
This also covers the empty conjunction and empty clauses. -/
private theorem all_implies_success (w x)
    (all : eval (model p φ fixed d) (allClauses (List.finRange m)) w x) :
    success φ fixed w := by
  obtain ⟨hx, seen⟩ := (all_iff (model p φ fixed d) _ w x).mp all
  have every (j : Fin m) : ∃ σ, x = some σ ∧ hit φ σ j := by
    obtain ⟨_, _, _, z, e, hz⟩ := seen j (mem_indices j)
    obtain ⟨σ, ez, good⟩ := at_clause p φ fixed d (j := j) hz
    exact ⟨σ, e.trans ez, good⟩
  by_cases hm : m = 0
  · exact ⟨fun _ => false, Or.inl hm, fun j => by have := j.isLt; omega⟩
  obtain ⟨σ, ex, _⟩ := every ⟨0, by omega⟩
  refine ⟨σ, Or.inr (ex ▸ hx), ?_⟩
  intro j
  obtain ⟨τ, eq, ok⟩ := every j
  exact (Option.some.inj (eq.symm.trans ex)) ▸ ok

private theorem rules (w) : Rules (model p φ fixed d) φ w := by
  constructor
  · intro i b x hx
    obtain ⟨hw, ex⟩ := at_stage p φ fixed d (t := i.val) hx
    let u : World n := ⟨i.val + 1, i.isLt, fun j => if j = i then b else w.bits j⟩
    have wu : extendsPath w u := by
      refine ⟨by simp [u, hw], ?_⟩
      intro j hj
      have ne : j ≠ i := by intro h; subst j; omega
      simp [u, ne]
    have liveU : visible fixed u none := Or.inr (Or.inl rfl)
    refine ⟨hx.1, u, wu, none, ex, (atom_iff p φ fixed d _ _ _).mpr ⟨liveU, ?_⟩,
      (atom_iff p φ fixed d _ _ _).mpr ⟨liveU, ?_⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ?_, Nat.lt_succ_self _⟩)))
      simp [u]
  · intro x hx
    have hw := (at_stage p φ fixed d (t := n) hx).1
    exact ⟨some w.bits, (atom_iff p φ fixed d _ _ _).mpr
      ⟨Or.inr (Or.inr ⟨hw, rfl⟩), Or.inr (Or.inl ⟨rfl, hw, rfl⟩)⟩⟩
  · rintro j ⟨i, b⟩ lit ⟨z, hz⟩ x ⟨hx, u, wu, y, e, hy⟩
    obtain ⟨hi, hbit⟩ := at_bit p φ fixed d (i := i) (b := b) hz
    have ey := at_leaf p φ fixed d hy
    have h : u.bits i = b := (wu.2 i hi).symm.trans hbit
    exact (atom_iff p φ fixed d _ _ _).mpr ⟨hx, Or.inr (Or.inr (Or.inr
      (Or.inr ⟨j, rfl, u.bits, e.trans ey, i, h.symm ▸ lit⟩)))⟩
  · rintro ⟨y, all⟩ x hx
    exact (atom_iff p φ fixed d _ _ _).mpr
      ⟨hx, Or.inl ⟨rfl, all_implies_success p φ fixed d w y all⟩⟩

theorem models : Models (encode p φ).axioms (model p φ fixed d) (root n) := by
  apply (models_iff p _ φ _).mpr
  exact ⟨⟨fun _ _ => ⟨none, Or.inr (Or.inl rfl)⟩, fun _ => Or.inr (Or.inl rfl)⟩,
    fun u _ => ⟨supports p φ fixed d u, rules p φ fixed d u⟩⟩

theorem start : eval (model p φ fixed d) (encode p φ).lhs (root n) none :=
  (atom_iff p φ fixed d _ _ _).mpr
    ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

end Prefix

/-- In both encodings the premises are consistent and the queried subclass
can be inhabited at the evaluation world, irrespective of satisfiability. -/
theorem consistent (φ : CNF n m) (d : DataMap (p.vocab.sig k)) :
    ∃ g : Frame _ d, ∃ w, Constant g w ∧ Models (encode p φ).axioms g w ∧
      ∃ x, eval g (encode p φ).lhs w x :=
  ⟨Prefix.model p φ true d, Prefix.root n, Prefix.constant p φ d _,
    Prefix.models p φ true d, none, Prefix.start p φ true d⟩

theorem constant_iff_sat (φ : CNF n m) (d : DataMap (p.vocab.sig k)) :
    ConstantEntails (encode p φ) d ↔ Sat φ := by
  constructor
  · intro h
    let g := Prefix.model p φ true d
    let w := Prefix.root n
    have yes := h g w (Prefix.constant p φ d w) (Prefix.models p φ true d)
      w (g.refl w) none (Prefix.start p φ true d)
    obtain ⟨σ, _, ok⟩ := Prefix.at_goal p φ true d yes
    exact ⟨σ, ok⟩
  · exact sat_entails p φ

/-- Under the public varying-domain semantics the leaf witnesses need
only appear at depth n. The starting object has no clause labels. -/
theorem varying_counter (φ : CNF n m) (hn : 0 < n) (hm : 0 < m)
    (d : DataMap (p.vocab.sig k)) : ¬Presence.Entails (encode p φ) .necessary d := by
  intro h
  let g := Prefix.model p φ false d
  let w := Prefix.root n
  have yes := h g w (Prefix.models p φ false d) w (g.refl w) none (Prefix.start p φ false d)
  obtain ⟨σ, here, _⟩ := Prefix.at_goal p φ false d yes
  simp [Prefix.visible, w, Prefix.root, Nat.ne_of_gt hm, Nat.ne_of_lt hn] at here

end ModalEL.ConstantDomain
