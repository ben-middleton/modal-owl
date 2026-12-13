import ModalDL.Direct.Walk

namespace ModalDL.Direct.Surface.Emit
open DL OWL Time Prog Time.Compiler
variable {s : Sig}

def addRules := array [both (tag 12 Program.r) (num 0),both (tag 14 Program.r) (num 0),
  both (tag 16 Program.r) (num 0)]

def row := both current.left (map current.right (term Program.r.outer.outer current))

def doc := both Program.signature
  (both (append addRules (map copy.right.left row)) (map copy.right.right row))

def ask : Kind → Prog
  | .consistency => num 0
  | .satisfiability => term Program.r.outer current
  | .instanceOf => both current.left (term Program.r.outer current.right)
  | .subclass => both (term Program.r.outer current.left) (term Program.r.outer current.right)

def emit (k : Kind) := both doc.outer (ask k)

theorem role (o : Document s) :
    Program.r.run (Code.document o) = Enc.role (fresh s) :=
  Program.r_eval (s:=s) {}

theorem rules_eval (o : Document s) :
    addRules.run (Code.document o) = .seq Code.law (rules s) := by
  simp only [addRules,run_array_cons,run_array_nil,run_both,run_tag,role]
  rfl

theorem row_eval (o : Document s) (u : D) (cs : List (Concept s)) :
    row.run (.pair (Code.document o) (.pair u (.seq Code.concept cs))) =
      .pair u (.seq Code.concept (cs.map concept)) :=
  pair_congr rfl (map_to (a:=Code.concept) rfl (fun _ _ => term_eval (role o) rfl))

theorem doc_eval (o : Document s) :
    doc.run (Code.document o) = Code.document (document o) := by
  unfold doc
  refine pair_congr (Program.signature_eval (s:=s) {}) (pair_congr
    (app_eval (rules_eval o) (map_to (a:=Code.law) (l:=o.laws) (k:=law) rfl ?_))
    (map_to (a:=Code.fact) (l:=o.facts) (k:=fact) rfl ?_))
  · intro a _
    simp only [Code.law,payload,law_roots]
    exact row_eval o _ _
  · intro a _
    simp only [Code.fact,assertion,fact_roots]
    exact row_eval o _ _

def input (o : Document s) (q : Ask s) := D.pair (Code.document o) (Code.question q)

theorem ask_eval (o : Document s) (q : Ask s) :
    (ask q.kind).run (input o q) = Code.question (question q) := by
  cases q with
  | consistency => rfl
  | satisfiability a => exact term_eval (role o) rfl
  | instanceOf i a => exact pair_congr rfl (term_eval (role o) rfl)
  | subclass c a => exact pair_congr (term_eval (role o) rfl) (term_eval (role o) rfl)

theorem emit_eval (o : Document s) (q : Ask s) :
    (emit q.kind).run (input o q) = input (document o) (question q) :=
  pair_congr (doc_eval o) (ask_eval o q)

/-- Direct reduction for the four questions in decoded syntax. -/
theorem correct (o : Document s) (q : Ask s) (d : Directory) (g : Eligible o q)
    (h : admissible o (q.roots o)) :
    let p := emit q.kind
    let x := input o q
    let y := input (document o) (question q)
    p.run x = y ∧ (Access.test o d q ↔ ordinary (document o) d (question q)) ∧
    admissible (document o) ((question q).roots (document o)) ∧
    (∀ a ∈ (question q).tab (document o), nonmodal a) ∧
    y.mass ≤ p.bound x.mass ∧ p.time x ≤ p.bound x.mass ∧ Polynomial p.bound := by
  have z := (emit q.kind).bounded (input o q)
  rw [emit_eval] at z
  exact ⟨emit_eval ..,accessible g d,profile h,nonmodal_output o q,z.1,z.2,(emit q.kind).poly⟩

end ModalDL.Direct.Surface.Emit
