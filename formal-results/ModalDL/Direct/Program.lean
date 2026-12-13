import ModalDL.DirectProfile
import ModalDL.Time.Batch

namespace ModalDL.Direct.Program
open DL Time Prog Compiler
variable {s : Sig}

def step :=
  let ex (p : Prog) := unary 6 env p
  let neg (p : Prog) := unary 4 (num 0) p
  tests opcode 10 (ex first)
    (tests opcode 11 (neg (ex (neg first))) (node tree.left first second))

theorem plainNode (k : Nat) (h : k≠10) (g : k≠11) (u p x y a b : D)
    (l : sweep step.run u x=a) (r : sweep step.run u y=b) :
    sweep step.run u (.node (.tag k p) x y)=.node (.tag k p) a b := by
  apply sweep_node _ _ _ _ _ _ _ _ l r
  · simp [step,opcode,tree,first,second,Time.frame,D.node,D.tag,h,g]
  · simp only [budget,D.node,D.mass]; omega

theorem role (a : Role s) : Enc.role (old a)=Enc.role a := by cases a <;> rfl

theorem translated (c : Expr s) :
    sweep step.run (Enc.role (fresh s)) (Enc.expr c)=Enc.plain (translate c) := by
  have z : sweep step.run (Enc.role (fresh s)) (.num 0)=.num 0 := rfl
  induction c with
  | label a => exact nomatch a
  | modal k a ih =>
    cases k
    · apply sweep_node _ _ _ _ _ _ _ _ ih z
      · rw [step,run_tests,if_pos (by rfl)]; rfl
      · have := Nat.log2_le_self 6
        simp only [translate,Enc.plain,Enc.term,budget,Enc.unary,D.node,D.mass,D.tag,Nat.log2_zero]
        omega
    · apply sweep_node _ _ _ _ _ _ _ _ ih z
      · rw [step,run_tests,if_neg (by change D.num 11≠.num 10; simp),run_tests,if_pos (by rfl)]
        rfl
      · have := Nat.log2_le_self 4
        have := Nat.log2_le_self 6
        simp only [translate,Term.only,Enc.plain,Enc.term,budget,Enc.unary,D.node,D.mass,
          D.tag,Nat.log2_zero]
        omega
  | nom a =>
    have p : Enc.person (s:=more s) a=Enc.person (s:=s) a := by cases a <;> rfl
    simp only [translate,Enc.plain,Enc.term,p]
    exact plainNode 3 (by decide) (by decide) _ (Enc.person a) _ _ _ _ z z
  | data t =>
    have p : Enc.test (s:=more s) ⟨t.prop,t.range,t.k⟩=Enc.test t := by
      rcases t with ⟨_|i,n,k⟩ <;> rfl
    simp only [translate,Enc.plain,Enc.term,p]
    exact plainNode 9 (by decide) (by decide) _ (Enc.test t) _ _ _ _ z z
  | conj a b ih jh => exact plainNode 5 (by decide) (by decide) _ _ _ _ _ _ ih jh
  | neg c ih => exact plainNode 4 (by decide) (by decide) _ _ _ _ _ _ ih z
  | ex a c ih =>
    simp only [translate,Enc.plain,Enc.term,role]
    exact plainNode 6 (by decide) (by decide) _ _ _ _ _ _ ih z
  | ge k a c ih =>
    simp only [translate,Enc.plain,Enc.term,role]
    exact plainNode 7 (by decide) (by decide) _ _ _ _ _ _ ih z
  | _ =>
    simp only [translate,Enc.plain,Enc.expr,Enc.term,Enc.leaf,role]
    apply plainNode _ (by decide) (by decide) _ _ _ _ _ _ z z

def term (r c : Prog) := after (fold step) (both r c)

theorem term_eval {r c : Prog} {x : D} {a : Expr s} (h : r.run x=Enc.role (fresh s))
    (e : c.run x=Enc.expr a) : (term r c).run x = Enc.plain (translate a) := by
  rw [term,run_after,run_both,h,e]
  exact translated a

end ModalDL.Direct.Program
