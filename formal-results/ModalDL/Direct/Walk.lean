import ModalDL.Direct.Admissible
import ModalDL.OWL.Encoding

namespace ModalDL.Direct.Surface.Emit
open DL OWL Time Prog Time.Compiler
variable {s : Sig}

def step :=
  tests opcode 10 (unary 6 env first)
    (tests opcode 11 (unary 15 env first) (node tree.left first second))

theorem defaultNode (k : Nat) (h : k≠10) (g : k≠11) (u p x y a b : D)
    (l : sweep step.run u x=a) (r : sweep step.run u y=b) :
    sweep step.run u (.node (.tag k p) x y)=.node (.tag k p) a b := by
  apply sweep_node _ _ _ _ _ _ _ _ l r
  · simp [step,opcode,tree,first,second,Time.frame,D.node,D.tag,h,g]
  · simp only [budget,D.node,D.mass]; omega

theorem persons : @Enc.person (more s) = @Enc.person s := by
  funext a
  cases a <;> rfl

theorem properties : @Enc.prop (more s) = @Enc.prop s := by
  funext p
  cases p <;> rfl

theorem walk (c : Concept s) :
    sweep step.run (Enc.role (fresh s)) (Code.concept c) = Code.concept (concept c) := by
  have z : sweep step.run (Enc.role (fresh s)) (.num 0)=.num 0 := rfl
  induction c with
  | possible a ih =>
    apply sweep_node _ _ _ _ _ _ _ _ ih z
    · rw [step,run_tests,if_pos (by rfl)]; rfl
    · have := Nat.log2_le_self 6
      simp only [concept,Code.concept,budget,Enc.unary,D.node,D.mass,D.tag,Nat.log2_zero]
      omega
  | necessary a ih =>
    apply sweep_node _ _ _ _ _ _ _ _ ih z
    · rw [step,run_tests,if_neg (by change D.num 11≠.num 10; simp),run_tests,if_pos (by rfl)]
      rfl
    · have := Nat.log2_le_self 15
      simp only [concept,Code.concept,budget,Enc.unary,D.node,D.mass,D.tag,Nat.log2_zero]
      omega
  | both a b ih jh => exact defaultNode 5 (by decide) (by decide) _ _ _ _ _ _ ih jh
  | either a b ih jh => exact defaultNode 14 (by decide) (by decide) _ _ _ _ _ _ ih jh
  | neg c ih => exact defaultNode 4 (by decide) (by decide) _ _ _ _ _ _ ih z
  | some r c ih | only r c ih | card _ _ r c ih =>
    simp only [concept,Code.concept,Program.role,Enc.unary]
    apply defaultNode _ (by decide) (by decide) _ _ _ _ _ _ ih z
  | _ =>
    simp only [concept,Code.concept,Enc.leaf,Program.role,persons,properties]
    apply defaultNode _ (by decide) (by decide) _ _ _ _ _ _ z z

def term (r c : Prog) := after (fold step) (both r c)

theorem term_eval {r c : Prog} {x : D} {a : Concept s} (h : r.run x=Enc.role (fresh s))
    (e : c.run x=Code.concept a) : (term r c).run x = Code.concept (concept a) := by
  rw [term,run_after,run_both,h,e]
  exact walk a

theorem payload (a : Law s) : Code.payload (law a) = Code.payload a := by
  have e : (fun r : Role s => Enc.role (old r)) = Enc.role := funext Program.role
  cases a <;> simp only [law,Code.payload,Program.role,D.seq_map,e,properties]

theorem assertion (a : Fact s) : Code.assertion (fact a) = Code.assertion a := by
  cases a <;> simp only [fact,Code.assertion,Program.role,persons,properties]

end ModalDL.Direct.Surface.Emit
