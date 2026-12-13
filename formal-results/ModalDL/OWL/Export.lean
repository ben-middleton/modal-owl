import ModalDL.OWL.ObjectSyntax

namespace ModalDL.OWL.Objects
open DL Time Time.Prog Time.Compiler
variable {s : Sig}

theorem range_index (n : Nat) : (Range.read n).index = n := by
  cases n with
  | zero => rfl
  | succ n => rw [Range.read]; split <;> first | split <;> simp [Range.index] <;> omega
                                               | simp [Range.index]; omega

def exportStep :=
  let n := num 0
  let k := payload.right.right
  let row := both payload.left payload.right.left
  tests opcode 3 (leaf 3 (array [payload])) <|
  tests opcode 7 (unary 7 (both n payload) first) <|
  tests opcode 9 (leaf 19 (both n (both k row))) <|
  node tree.left first second

theorem export_tree (c : Expr s) :
    sweep exportStep.run (.num 0) (Enc.expr c) = Code.concept (showC c) := by
  have z : sweep exportStep.run (.num 0) (.num 0) = .num 0 := rfl
  induction c with
  | label i => exact nomatch i
  | conj a b ih jh =>
    apply sweep_node _ _ (.tag 5) _ _ _ _ _ ih jh
    · rfl
    · simp only [showC,Code.concept,budget,D.mass,D.node]; omega
  | ge k r c ih =>
    apply sweep_node _ _ (.tag 7 (.pair (.num k) (Enc.role r))) _ _ _ _ _ ih z
    · rfl
    · simp only [showC,Code.concept,Code.compare,Enc.unary,D.node,D.tag,budget,D.mass,
        Nat.log2_zero]; omega
  | data t =>
    apply sweep_node _ _ (.tag 9 (Enc.test t)) _ _ _ _ _ z z
    · rw [showC,Code.concept,range_index]; rfl
    · have := Nat.log2_le_self 19
      simp only [showC,Code.concept,Code.compare,Enc.leaf,Enc.test,range_index,budget,
        D.node,D.tag,D.mass,Nat.log2_zero]; omega
  | nom a =>
    apply sweep_node _ _ (.tag 3 (Enc.person a)) _ _ _ _ _ z z
    · rfl
    · simp only [showC,Code.concept,Enc.leaf,D.node,D.tag,D.seq,budget,D.mass,Nat.log2_zero]
      omega
  | modal k c ih =>
    apply sweep_node _ _ (.tag (Enc.modality k)) _ _ _ _ _ ih z
    · cases k <;> rfl
    · cases k <;> simp only [showC,Code.concept,Enc.unary,Enc.modality,budget,D.mass,D.node] <;>
        omega
  | neg c ih | ex _ c ih =>
    simp only [Enc.expr,Enc.term,Enc.unary]
    apply sweep_node _ _ _ _ _ _ _ _ ih z
    · rfl
    · simp only [showC,Code.concept,Enc.unary,budget,D.mass,D.node]; omega
  | _ =>
    simp only [Enc.expr,Enc.term,Enc.leaf]
    apply sweep_node _ _ _ _ _ _ _ _ z z
    · rfl
    · simp only [showC,Code.concept,Enc.leaf,budget,D.mass,D.node]; omega

def exportC (a : Prog) := after (fold exportStep) (both (num 0) a)
def exportR :=
  let p := current.right
  both (tests current.left 0 (tag 4 p) (tag 6 (array [p.left,p.right]))) (num 0)
def exportP := both (tag 0) (array [exportC current.left,exportC current.right])

theorem exportP_eval (x) (p : Expr s × Expr s) :
    exportP.run (.pair x (Enc.pairOf Enc.expr p)) = Code.law (showP p) :=
  pair_congr rfl (pair_congr (export_tree p.1) (pair_congr (export_tree p.2) rfl))

def render (doc fs : Prog) :=
  let t := doc.right
  both doc.left (both (append (map (rs t) exportR) (map (subs t) exportP)) fs)

variable (b : Lower.Batch)

theorem render_eval {x} {doc a : Prog} (fs : List (Fact b.sig))
    (g : doc.run x = Enc.input b.ontology.input) (h : a.run x = .seq Code.fact fs) :
    (render doc a).run x = Code.document (document b fs) := by
  rw [render,run_both,run_both]
  refine pair_congr (by rw [run_left,g]; rfl) (pair_congr (app_eval ?_ ?_) h)
  · refine map_to (a:=Enc.roleLaw) ?_ ?_
    · rw [rs,run_left,run_right,g]; rfl
    · intro r _; cases r <;> rfl
  · refine map_to (a:=Enc.pairOf Enc.expr) ?_ (fun p _ => exportP_eval _ p)
    rw [subs,run_left,run_right,run_right,run_right,g]; rfl

end ModalDL.OWL.Objects
