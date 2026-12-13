import ModalDL.Time.Prepared
import ModalDL.BatchSize

namespace ModalDL.Time
open DL Lower Roles
variable {s : Sig}
namespace Enc
open D

def bare : Concept s → D
  | .top => leaf 0
  | .atom i => leaf 1 (num i)
  | .nom i => leaf 3 (fin i)
  | .neg c => unary 4 (num 0) (bare c)
  | .conj a b => node (tag 5) (bare a) (bare b)
  | .ex r c => unary 6 (role r) (bare c)
  | .ge k r c => unary 7 (pair (num k) (role r)) (bare c)
  | .self r => leaf 8 (role r)

def seed (t : Seed) :=
  pair (sig t.sig) (pair (seq roleLaw t.roles) (pair (seq (pairOf bare) t.sub) (bare t.goal)))

def batch (b : Batch) := seq (fun i => seed (b.item i)) (List.finRange b.count)

end Enc

namespace Lowering
open Prog Compiler

def index (i n a : Prog) := bin .add i (bin .mul a n)
def roleAt (i n a : Prog) :=
  let z := both a.left (index i n a.right)
  tests a.left 0 z (tests a.left 1 z a)

variable (b : Batch) (i : Fin b.count)

theorem index_eval {x j n a k} (hi : Prog.run j x = Enc.fin i)
    (hn : Prog.run n x = .num b.count) (ha : Prog.run a x = .num k) :
    (index j n a).run x = .num (b.code i k) := by
  rw [index,run_bin,run_bin,hi,hn,ha]; rfl

theorem roleAt_eval (r : Role (b.item i).sig) {x j n a}
    (hi : Prog.run j x = Enc.fin i) (hn : Prog.run n x = .num b.count)
    (ha : Prog.run a x = Enc.role r) :
    (roleAt j n a).run x = Enc.role (rename (b.symbols i).prop r) := by
  cases r <;> simp [roleAt,index,hi,hn,ha,Enc.role,D.tag,rename,Op.run] <;> rfl

theorem code_cost (k : Nat) :
    (D.num (b.code i k)).mass ≤ (Enc.fin i).mass + (D.num b.count).mass + (D.num k).mass + 2 := by
  have := D.log_product k b.count
  have := D.log_sum i.val (k*b.count)
  simp only [Enc.fin,D.mass,Batch.code]; omega

theorem rename_cost (r : Role (b.item i).sig) :
    (Enc.role (rename (b.symbols i).prop r)).mass ≤
      (Enc.fin i).mass + (D.num b.count).mass + (Enc.role r).mass + 2 := by
  cases r with
  | fwd a | rev a =>
    have := code_cost b i a.val
    simp only [Enc.role,rename,Enc.fin,Batch.symbols,D.tag,D.mass] at *
    omega
  | _ => simp [Enc.role,rename]; omega

def privateStep :=
  let j := env.left
  let n := env.right
  let role := roleAt j n
  tests opcode 1 (leaf 1 (index j n (bin .add payload (num 2)))) (
  tests opcode 3 (leaf 3 (tag 0 (index j n payload))) (
  tests opcode 6 (unary 6 (role payload) first) (
  tests opcode 7 (unary 7 (both payload.left (role payload.right)) first) (
  tests opcode 8 (leaf 8 (role payload)) (node tree.left first second)))))

def info := D.pair (Enc.fin i) (D.num b.count)

theorem rename_eval (c : Concept (b.item i).sig) :
    sweep privateStep.run (info b i) (Enc.bare c) = Enc.expr ((b.symbols i).embed c) := by
  have z : sweep privateStep.run (info b i) (.num 0) = .num 0 := rfl
  have := Nat.log2_le_self 2
  induction c with
  | top =>
    apply sweep_node _ _ (.tag 0) _ _ _ _ _ z z
    · rfl
    · simp only [budget,Map.embed,Enc.expr,Enc.term,Enc.leaf,D.node,D.mass]; omega
  | atom j =>
    apply sweep_node _ _ (.tag 1 (.num j)) _ _ _ _ _ z z
    · rfl
    · have hc := code_cost b i (j+2)
      have := D.log_sum j 2
      simp only [info,budget,Map.embed,Enc.expr,Enc.term,Enc.leaf,Enc.fin,
        Batch.symbols,Batch.privateName,D.node,D.tag,D.mass] at *
      omega
  | nom a =>
    apply sweep_node _ _ (.tag 3 (Enc.fin a)) _ _ _ _ _ z z
    · rfl
    · have hc := code_cost b i a.val
      simp only [info,budget,Map.embed,Enc.expr,Enc.term,Enc.leaf,Enc.person,Enc.fin,
        Batch.symbols,D.node,D.tag,D.mass,Nat.log2_zero] at *
      omega
  | neg c ih =>
    apply sweep_node _ _ (.tag 4) _ _ _ _ _ ih z
    · rfl
    · simp only [budget,Map.embed,Enc.expr,Enc.term,Enc.unary,D.node,D.mass]; omega
  | conj c e ih jh =>
    apply sweep_node _ _ (.tag 5) _ _ _ _ _ ih jh
    · rfl
    · simp only [budget,Map.embed,Enc.expr,Enc.term,D.node,D.mass]; omega
  | ex r c ih =>
    apply sweep_node _ _ (.tag 6 (Enc.role r)) _ _ _ _ _ ih z
    · simp [privateStep,opcode,tree,first,frame,D.tag,D.node]
      exact congrArg (fun t => Enc.unary 6 t (Enc.expr ((b.symbols i).embed c)))
        (roleAt_eval b i r rfl rfl rfl)
    · have sz := rename_cost b i r
      simp only [D.mass] at sz
      simp only [info,budget,Map.embed,Enc.expr,Enc.term,Enc.unary,D.node,D.tag,D.mass]
      omega
  | ge k r c ih =>
    apply sweep_node _ _ (.tag 7 (.pair (.num k) (Enc.role r))) _ _ _ _ _ ih z
    · simp [privateStep,opcode,tree,first,frame,D.tag,D.node]
      exact congrArg (fun t => Enc.unary 7 (.pair (.num k) t) (Enc.expr ((b.symbols i).embed c)))
        (roleAt_eval b i r rfl rfl rfl)
    · have sz := rename_cost b i r
      simp only [D.mass] at sz
      simp only [info,budget,Map.embed,Enc.expr,Enc.term,Enc.unary,D.node,D.tag,D.mass]
      omega
  | self r =>
    apply sweep_node _ _ (.tag 8 (Enc.role r)) _ _ _ _ _ z z
    · simp [privateStep,opcode,tree,frame,D.tag,D.node]
      exact congrArg (fun t => Enc.leaf 8 t) (roleAt_eval b i r rfl rfl rfl)
    · have sz := rename_cost b i r
      simp only [D.mass] at sz
      simp only [info,budget,Map.embed,Enc.expr,Enc.term,Enc.leaf,D.node,D.tag,D.mass]
      omega

end Lowering
end ModalDL.Time
