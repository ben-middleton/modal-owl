import ModalEL.FP.Hierarchy
import ModalEL.Datatypes

/-! The hard fragment uses only conjunctions of class names, top and
atomic conclusions. Every closed set of labels is realized at the only
object of a one-world model, simultaneously for all queries. -/

namespace ModalEL.FP.Horn
open ModalDL.Time
variable {A B : Type}

structure Rule (A : Type) where
  body : List A
  head : A

def Rule.map (f : A → B) (r : Rule A) : Rule B := ⟨r.body.map f, f r.head⟩

def Closed (rules : List (Rule A)) (P : A → Prop) :=
  ∀ r ∈ rules, (∀ a ∈ r.body, P a) → P r.head

def Follows (rules : List (Rule A)) (i j : A) :=
  ∀ P, Closed rules P → P i → P j

theorem rename {f : A → B} (inj : ∀ {i j}, f i = f j → i = j)
    (rs : List (Rule A)) (i j) :
    Follows (rs.map (Rule.map f)) (f i) (f j) ↔ Follows rs i j := by
  constructor
  · intro h P closed start
    let Q := fun b => ∃ a, f a = b ∧ P a
    have back (a) (ha : Q (f a)) : P a := by
      obtain ⟨b, eq, hb⟩ := ha
      exact inj eq ▸ hb
    apply back j
    apply h Q _ ⟨i, rfl, start⟩
    intro r hr ok
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
    exact ⟨r.head, rfl, closed r mem (fun a ha => back a (ok _ (List.mem_map_of_mem ha)))⟩
  · intro h P closed start
    apply h (P ∘ f) _ start
    intro r hr ok
    exact closed _ (List.mem_map_of_mem hr) (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ok a ha)

def v : Vocabulary := ⟨0,0,0⟩

def antecedent : List Nat → Expr v
  | [] => .top
  | i :: l => .conj (.atom i) (antecedent l)

def law (r : Rule Nat) : Statement v := .sub (antecedent r.body) (.atom r.head)
def laws (rs : List (Rule Nat)) := rs.map (fun r => OWLAxiom.core (law r))

structure Task where
  rules : List (Rule Nat)
  names : List Nat

def Task.legal (x : Task) :=
  x.names.Nodup ∧ ∀ r ∈ x.rules, r.head ∈ x.names ∧ ∀ a ∈ r.body, a ∈ x.names

def Task.batch (x : Task) : Batch :=
  ⟨v, canonicalMap _ (fun _ => .all), laws x.rules, x.names⟩

variable (rs : List (Rule Nat)) {k : Nat} {d : DataMap (v.sig k)}

private theorem antecedent_eval (g : Frame _ d) (w x) (xs) :
    Presence.eval g (antecedent xs) w x ↔
      Presence.live g w x ∧ ∀ i ∈ xs, Presence.eval g (.atom i) w x := by
  induction xs with
  | nil => simp [antecedent, Presence.eval]
  | cons i xs ih =>
    rw [antecedent, Presence.eval, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem model_iff (g : Frame _ d) (w) :
    Presence.Models (laws rs) g w ↔ Presence.Domains g w ∧
      ∀ u, g.acc w u → ∀ x, Presence.live g u x →
        Closed rs (fun i => Presence.eval g (.atom i) u x) := by
  simp only [Presence.Models, laws, List.forall_mem_map, Presence.holds,
    OWLAxiom.normalize, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, law, Presence.law, antecedent_eval]
  exact and_congr_right fun _ =>
    ⟨fun h u hu x hx r hr ok => h r hr u hu x ⟨hx, ok⟩,
      fun h r hr u hu x hx => h u hu x hx.1 r hr hx.2⟩

def singleton (d : DataMap (v.sig k)) (P : Nat → Prop) : Frame _ d where
  World := Unit
  nonempty := ⟨()⟩
  Object := Unit
  loc _ := {
    Obj := Unit
    name := fun _ => ()
    named := fun _ => True
    named_ok := fun _ => trivial
    atom := fun | 0, _ => True | i+1, _ => P (i / 2)
    op := fun _ _ _ => False
    dp := fun _ _ _ => False
    proxy := fun _ _ => False }
  inhabited := fun _ => ⟨()⟩
  place := fun _ x => x
  inj := fun _ => id
  rigid := fun _ _ _ => rfl
  acc := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

private theorem one (P : Nat → Prop) (i : Nat) :
    Presence.eval (singleton d P) (.atom i) () () ↔ P i := by
  change True ∧ P (2*i / 2) ↔ _
  rw [show 2*i / 2 = i by omega, true_and]

theorem realizes (d : DataMap (v.sig k)) {P} (h : Closed rs P) :
    Presence.Models (laws rs) (singleton d P) () := by
  refine (model_iff rs _ _).mpr ⟨⟨fun _ _ => ⟨(), trivial⟩, fun _ => trivial⟩, ?_⟩
  intro u _ x _ r hr ok
  cases u; cases x
  exact (one P _).mpr (h r hr fun a ha => (one P a).mp (ok a ha))

theorem consistent (d : DataMap (v.sig k)) :
    ∃ g : Frame _ d, ∃ w, Presence.Models (laws rs) g w ∧
      ∃ x, ∀ i, Presence.eval g (.atom i) w x :=
  ⟨singleton d (fun _ => True), (), realizes rs d (fun _ _ _ => trivial),
    (), fun i => (one _ i).mpr trivial⟩

theorem entails_iff (d : DataMap (v.sig k)) (i j : Nat) :
    Presence.Entails (Presence.pair (laws rs) i j) .necessary d ↔ Follows rs i j := by
  constructor
  · intro h P closed start
    exact (one (d := d) P j).mp (h (singleton d P) () (realizes rs d closed) () trivial ()
      ((one (d := d) P i).mpr start))
  · intro h g w model u hu x start
    exact h _ (((model_iff rs g w).mp model).2 u hu x start.1) start

theorem task_iff (x : Task) (i j) : x.batch.entails i j ↔ Follows x.rules i j :=
  entails_iff x.rules _ i j

theorem ranges (i j) :
    (Presence.pair (laws rs) i j).normalize.rangeOK ∧
    (Presence.pair (laws rs) i j).normalize.expandedRangeOK := by
  have normal : (Presence.pair (laws rs) i j).normalize.axioms = rs.map law := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact congrArg (law r :: ·) ih
  constructor
  · intro pre last sup c _ h
    simp [normal, law] at h
  · intro pre last sup c _ h
    simp [expandedChains, normal, law] at h

/-- A rule is a pair of the list of premise names and the conclusion.
The signature directory is the second component of the classification input. -/
def encode (r : Rule Nat) := D.pair (D.seq D.num r.body) (.num r.head)

end ModalEL.FP.Horn
