import ModalDL.Time.Parallel

/-! Classify the requested vocabulary in the supplied order. The output
is the complete row-major matrix of necessary atomic inclusions. -/
namespace ModalDL.Time
open DL Roles Decision FunctionProblem Prog

structure Classify where
  schema : D
  sig : Sig
  ontology : Ontology sig
  bank : Option (Bank (Role sig))
  names : List Nat

namespace Classify
variable (h : Classify) (d : Datatypes) (l : Level)

def code := D.pair (.pair h.schema (packCode Enc.oldBank h.bank (Enc.input h.ontology.input)))
  (D.seq D.num h.names)
def legal := Profile h.ontology.input ∧ ready l (source h.ontology.input.roles) h.bank
def pairs := h.names.flatMap (fun i => h.names.map (Prod.mk i))

theorem length : h.pairs.length = h.names.length*h.names.length := by
  have general (xs : List Nat) :
      (xs.flatMap (fun i => h.names.map (Prod.mk i))).length = xs.length*h.names.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  exact general h.names

def entails (i j : Nat) :=
  h.ontology.subclass (d h.schema) (.atom i) (.atom j)

noncomputable def matrix := D.seq (fun p => bit (h.entails d p.1 p.2)) h.pairs

def ask (p : Nat × Nat) : Request :=
  ⟨h.schema,h.sig,h.ontology,.subclass (.atom p.1) (.atom p.2),h.bank⟩

theorem ask_legal (g : h.legal l) (p) :
    (witnessProblem d l .subclass).legal (h.ask p) :=
  ⟨rfl,add_goal (c:=.atom p.1) (e:=.atom p.2) g.1 (fun _ => trivial)
    (fun _ => trivial),g.2⟩

def allPairs :=
  let base := copy.outer.outer.left
  let classes := both (leaf 1 current.outer) (leaf 1 current)
  bind copy.right (map copy.right.outer (both base.left (both base.right classes)))

theorem allPairs_eval : allPairs.run h.code = D.seq (fun p => (h.ask p).code) h.pairs :=
  bind_to (a:=D.num) rfl (fun _ _ => map_to (a:=D.num) rfl (fun _ _ => rfl))

theorem exact_count : (allPairs.run h.code).list.length = h.names.length*h.names.length := by
  rw [allPairs_eval,D.list_seq,List.length_map,h.length]

def invert := map copy.right (after flip current)

theorem matrix_eval (L : D → Prop)
    (good : ∀ x, (witnessProblem d l .subclass).legal x →
      (L x.code ↔ (witnessProblem d l .subclass).yes x))
    (ok : h.legal l) :
    invert.run (.pair h.code (replies L (allPairs.run h.code))) = h.matrix d := by
  rw [allPairs_eval,replies,D.list_seq,D.seq_map]
  refine map_eval _ _ _ (fun p => bit (L (h.ask p).code)) h.pairs _ rfl ?_
  intro p _
  exact flip_bit (good _ (h.ask_legal d l ok p))

end Classify

noncomputable def hierarchy (d : Datatypes) (l : Level) : FunctionProblem where
  Input := Classify
  code := Classify.code
  legal h := h.legal l
  output h := h.matrix d

noncomputable def consistentHierarchy (d : Datatypes) (l : Level) : FunctionProblem :=
  {hierarchy d l with legal := fun h => h.legal l ∧ h.ontology.consistent (d h.schema)}

theorem hierarchy_upper {d l} (h : Member l (ordinary d l)) :
    Parallel l (hierarchy d l) ∧ Parallel l (consistentHierarchy d l) := by
  obtain ⟨L,g,z⟩ := (h.pull (upper d l .subclass)).totalize
  exact ⟨⟨L,Classify.allPairs,Classify.invert,g,fun q hq => q.matrix_eval d l L z hq⟩,
    ⟨L,Classify.allPairs,Classify.invert,g,fun q hq => q.matrix_eval d l L z hq.1⟩⟩

end ModalDL.Time
