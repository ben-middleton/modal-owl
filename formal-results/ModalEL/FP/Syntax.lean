import ModalEL.FP.Horn
import ModalDL.Automaton.Filter

/-! A uniform encoding of the typed Modal EL input, including expressions
outside the hard fragment. The literal directory lists the exact type of
each decoded value. Rigid names also have an explicit directory. -/

namespace ModalEL.FP.Full

open ModalDL.Time
open ModalDL.Regex.Emit (seq_injective)

structure Document where
  people : Nat
  literals : Nat
  tags : Fin literals → Tag
  axioms : List (OWLAxiom ⟨people, 0, literals⟩)
  ids : List Nat

def Document.batch (x : Document) : Batch :=
  ⟨⟨x.people, 0, x.literals⟩, canonicalMap _ x.tags, x.axioms, x.ids⟩

def ofHorn (x : Horn.Task) : Document := ⟨0, 0, fun _ => .all, Horn.laws x.rules, x.names⟩

namespace Code
variable {v : Vocabulary} {s : Sig}

def primitive : Tag → D
  | .all => .num 0
  | .num i => .tag 1 (.num i.val)
  | .str i => .tag 2 (.num i.val)
  | .time i => .tag 3 (.num i.val)
  | .xml => .num 4
  | .hex => .num 5
  | .base64 => .num 6
  | .iri => .num 7

def individual : Individual v → D
  | .inl i => .tag 0 (.num i.val)
  | .inr i => .tag 1 (.num i.val)

def role : Role → D
  | .top => .num 0
  | .bot => .num 1
  | .named i => .tag 2 (.num i)

def dataRole : DRole → D
  | .bot => .num 0
  | .named i => .tag 1 (.num i)

def dataRange : DR s → D
  | .base t => .tag 0 (primitive t)
  | .one i => .tag 1 (.num i.val)
  | .inter c d => .node (.num 2) (dataRange c) (dataRange d)

def term : Expr v → D
  | .top => .num 0
  | .bot => .num 1
  | .atom i => .tag 2 (.num i)
  | .nom i => .tag 3 (individual i)
  | .conj c d => .node (.num 4) (term c) (term d)
  | .someR r c => .node (.num 5) (role r) (term c)
  | .self r => .tag 6 (role r)
  | .dataSome r d => .node (.num 7) (dataRole r) (dataRange d)
  | .diamond c => .tag 8 (term c)

def statement : Statement v → D
  | .sub c d => .node (.num 0) (term c) (term d)
  | .chain rs r => .node (.num 1) (.seq role rs) (role r)
  | .range r c => .node (.num 2) (role r) (term c)
  | .equivRoles rs => .tag 3 (.seq role rs)
  | .dsub r q => .node (.num 4) (dataRole r) (dataRole q)
  | .drange r t => .node (.num 5) (dataRole r) (dataRange t)
  | .functional r => .tag 6 (dataRole r)
  | .key c rs ds => .node (.num 7) (term c) (.pair (.seq role rs) (.seq dataRole ds))

def ax : OWLAxiom v → D
  | .core a => .tag 0 (statement a)
  | .equivalentClasses cs => .tag 1 (.seq term cs)
  | .disjointClasses cs => .tag 2 (.seq term cs)
  | .objectDomain r c => .node (.num 3) (role r) (term c)
  | .dataDomain r c => .node (.num 4) (dataRole r) (term c)
  | .subObjectProperty r t => .node (.num 5) (role r) (role t)
  | .reflexive r => .tag 6 (role r)
  | .transitive r => .tag 7 (role r)
  | .equivalentDataProperties rs => .tag 8 (.seq dataRole rs)
  | .classMember a c => .node (.num 9) (individual a) (term c)
  | .objectAssertion a r b => .node (.num 10) (individual a) (.pair (role r) (individual b))
  | .negativeObjectAssertion a r b =>
    .node (.num 11) (individual a) (.pair (role r) (individual b))
  | .dataAssertion a r i => .node (.num 12) (individual a) (.pair (dataRole r) (.num i.val))
  | .negativeDataAssertion a r i =>
    .node (.num 13) (individual a) (.pair (dataRole r) (.num i.val))
  | .sameIndividuals xs => .tag 14 (.seq individual xs)
  | .differentIndividuals xs => .tag 15 (.seq individual xs)
  | .subTopData => .num 16
  | .annotationOrDeclaration => .num 17

def doc (x : Document) :=
  D.pair (.seq D.num (List.range x.people))
    (.pair (.seq (primitive ∘ x.tags) (List.finRange x.literals)) (.seq ax x.axioms))

private theorem prim_inj (a b) : primitive a = primitive b ↔ a=b := by
  cases a <;> cases b <;> simp [primitive, D.tag, Fin.val_inj]
private theorem id_inj (a b : Individual v) : individual a = individual b ↔ a=b := by
  cases a <;> cases b <;> simp [individual, D.tag, Fin.val_inj]
private theorem role_inj (a b) : role a = role b ↔ a=b := by
  cases a <;> cases b <;> simp [role, D.tag]
private theorem dr_inj (a b) : dataRole a = dataRole b ↔ a=b := by
  cases a <;> cases b <;> simp [dataRole, D.tag]
private theorem range_inj (a b : DR s) : dataRange a = dataRange b ↔ a=b := by
  induction a generalizing b <;> cases b <;>
    simp [dataRange, D.tag, D.node, prim_inj, Fin.val_inj, *]
private theorem term_inj (a b : Expr v) : term a = term b ↔ a=b := by
  induction a generalizing b <;> cases b <;>
    simp [term, D.tag, D.node, role_inj, dr_inj, id_inj, range_inj, *]
private theorem st_inj (a b : Statement v) : statement a = statement b ↔ a=b := by
  cases a <;> cases b <;> simp [statement, D.tag, D.node, role_inj, dr_inj,
    seq_injective role_inj, seq_injective dr_inj, term_inj, range_inj]

set_option maxHeartbeats 800000 in
private theorem ax_inj (a b : OWLAxiom v) : ax a = ax b ↔ a=b := by
  cases a <;> cases b <;> simp [ax, D.tag, D.node, st_inj, role_inj, dr_inj,
    seq_injective dr_inj, seq_injective term_inj, seq_injective id_inj,
    id_inj, term_inj, Fin.val_inj]

theorem injective {x y : Document} (e : doc x = doc y) (h : x.ids = y.ids) : x = y := by
  cases x with | mk n k tags laws ids =>
  cases y with | mk n' k' tags' laws' ids' =>
  obtain ⟨names, rest⟩ := D.pair.inj e
  obtain ⟨lits, seq⟩ := D.pair.inj rest
  have hn := congrArg (fun x => x.list.length) names
  have hk := congrArg (fun x => x.list.length) lits
  simp only [D.list_seq, List.length_map, List.length_range, List.length_finRange] at hn hk
  change n = n' at hn
  change k = k' at hk
  subst n' k'
  have ht : tags = tags' := by
    have ht := congrArg D.list lits
    simp only [D.list_seq, List.map_inj_left] at ht
    exact funext (fun i => (prim_inj ..).mp (ht i (ModalDL.DL.fin_mem i)))
  have hl : laws = laws' := (seq_injective ax_inj ..).mp seq
  change ids = ids' at h
  rw [ht, hl, h]

end Code
end ModalEL.FP.Full
