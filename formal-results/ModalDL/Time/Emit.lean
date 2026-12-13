import ModalDL.Time.Builders

namespace ModalDL.Time.Compiler
open DL Prog Build
variable {s : Sig} {m : Nat}

def emitStep :=
  tests opcode 1 (leaf 1 (tag 0 payload)) (
  tests opcode 2 (bit payload) (
  tests opcode 3 (object payload) (
  tests opcode 6 (someC (relabel payload) first) (
  tests opcode 7 (ge payload.left (relabel payload.right) first) (
  tests opcode 8 (leaf 8 (relabel payload)) (
  tests opcode 9 (leaf 9 (both (main payload.left) payload.right))
    (node tree.left first second)))))))

theorem rel_cost (r : Role s) : (Enc.op (Target.relabel (m:=m) r)).mass ≤
    (Enc.role r).mass + 8 := by
  have := Nat.log2_le_self 1
  have := Nat.log2_le_self 2
  cases r <;> simp only [Enc.op,Target.relabel,Enc.letter,Enc.role,D.tag,D.mass,
    Nat.log2_zero] <;> omega

theorem main_cost (p : P s) : (Enc.field (Target.main (s:=s) p)).mass ≤
    (Enc.prop (s:=s) p).mass + 4 := by
  cases p <;> simp [Target.main,Enc.field,Enc.prop,D.tag,D.mass] <;> omega

theorem emit_step (c : Plain s m) :
    sweep emitStep.run (.num 0) (Enc.plain c) = Enc.concept (Target.translate c) := by
  have z : sweep emitStep.run (.num 0) (.num 0) = .num 0 := rfl
  have := Nat.log2_le_self 1
  have := Nat.log2_le_self 3
  have := Nat.log2_le_self 6
  have := Nat.log2_le_self 9
  induction c with
  | modal a => exact nomatch a
  | conj c d ih jh =>
    apply sweep_node _ _ (.tag 5) _ _ _ _ _ ih jh
    · rfl
    · simp only [Target.translate,Enc.concept,budget,D.node,D.mass]; omega
  | neg c ih =>
    apply sweep_node _ _ (.tag 4) _ _ _ _ _ ih z
    · rfl
    · simp only [Target.translate,Enc.concept,Enc.unary,budget,D.node,D.mass]; omega
  | ex r c ih =>
    apply sweep_node _ _ (.tag 6 (Enc.role r)) _ _ _ _ _ ih z
    · simp [emitStep,opcode,tree,payload,first,second,frame,D.tag,D.node,someC]
      exact congrArg (fun t => Enc.unary 6 t (Enc.concept (Target.translate c)))
        (relabel_eval (r:=r) (m:=m) rfl)
    · have := rel_cost (m:=m) r
      simp only [Target.translate,Enc.concept,Enc.unary,D.tag,budget,D.node,D.mass]; omega
  | ge k r c ih =>
    apply sweep_node _ _ (.tag 7 (.pair (.num k) (Enc.role r))) _ _ _ _ _ ih z
    · simp [emitStep,opcode,tree,payload,first,second,frame,D.tag,D.node,ge]
      exact congrArg (fun t => Enc.unary 7 (.pair (.num k) t) (Enc.concept (Target.translate c)))
        (relabel_eval (r:=r) (m:=m) rfl)
    · have := rel_cost (m:=m) r
      simp only [Target.translate,Enc.concept,Enc.unary,D.tag,budget,D.node,D.mass]; omega
  | self r =>
    apply sweep_node _ _ (.tag 8 (Enc.role r)) _ _ _ _ _ z z
    · simp [emitStep,opcode,tree,payload,frame,D.tag,D.node]
      exact congrArg (fun t => Enc.leaf 8 t) (relabel_eval (r:=r) (m:=m) rfl)
    · have := rel_cost (m:=m) r
      simp only [Target.translate,Enc.concept,Enc.leaf,D.tag,budget,D.node,D.mass]; omega
  | data u =>
    apply sweep_node _ _ (.tag 9 (Enc.test u)) _ _ _ _ _ z z
    · simp [emitStep,opcode,tree,payload,frame,D.tag,D.node]
      exact congrArg (fun t => Enc.leaf 9 (.pair t (.pair (.num u.range) (.num u.k))))
        (main_eval (s:=s) (p:=u.prop) rfl)
    · have := main_cost (s:=s) u.prop
      simp only [Target.translate,Target.ask,Enc.concept,Enc.leaf,Enc.test,D.tag,budget,D.node,D.mass]
      omega
  | _ =>
    simp only [Enc.plain,Enc.term,Enc.leaf]
    apply sweep_node _ _ _ _ _ _ _ _ z z
    · rfl
    · simp only [Target.translate,Target.tag,Target.flag,Enc.concept,Enc.atom,Enc.letter,
        Enc.op,Enc.leaf,Enc.unary,D.tag,budget,D.node,D.mass,Nat.log2_zero]
      omega

def emit (p : Prog) := after (fold emitStep) (both (num 0) p)

theorem emit_eval {p : Prog} {x} {a : Plain s m} (g : p.run x = Enc.plain a) :
    (emit p).run x = Enc.concept (Target.translate a) := by
  rw [emit,run_after,run_both,g]
  exact emit_step a

end ModalDL.Time.Compiler
