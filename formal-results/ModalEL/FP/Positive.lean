import ModalEL.FP.Profile
import ModalEL.FP.Solver

/-! The restricted and general classification problems have exactly the
same input and output encoding. A polynomial tree fold recovers a rule's
premise list from its right-associated conjunction of class names. -/

namespace ModalEL.FP.Full
open ModalDL.Time Prog Horn

def positive : Profile where
  accepts d := ∃ t : Task, t.legal ∧ d = ofHorn t
  includes t h := ⟨t, h, rfl⟩

private def collect := both copy.left.right.right.left.right copy.right.right

private theorem collect_eval (xs : List Nat) :
    sweep collect.run (.num 0) (Code.term (antecedent xs)) = D.seq D.num xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [antecedent, Code.term]
    refine sweep_node _ _ _ _ _ (.num 0) _ _ rfl ih rfl ?_
    simp only [budget, D.node, Code.term, D.tag, D.seq, D.mass]
    omega

private def unpack :=
  let operands := current.right.right
  both (after (fold collect) (both (num 0) operands.left)) operands.right.right

theorem unpack_eval (env : D) (r : Rule Nat) :
    unpack.run (.pair env (Code.ax (.core (law r)))) = encode r :=
  congrArg (fun b => D.pair b (.num r.head)) (collect_eval r.body)

def single := after solve (both (map copy.left.left.right.right unpack) copy.right)

theorem single_eval : (presentation positive).PairProgram single := by
  intro (x : Document) hx a _ b _
  obtain ⟨t, _, e⟩ := hx.2.2
  change x = ofHorn t at e
  subst x
  have h : (map copy.left.left.right.right unpack).run
      (.pair ((presentation positive).code (ofHorn t)) (.pair (.num a) (.num b))) = D.seq encode t.rules := by
    refine map_eval _ _ _ (fun r => Code.ax (.core (law r))) _ _ ?_
      (fun r _ => unpack_eval _ r)
    change D.seq Code.ax (laws t.rules) = _
    rw [laws, D.seq_map]
  rw [single, run_after, run_both]
  change solve.run (.pair ((map copy.left.left.right.right unpack).run
    (.pair ((presentation positive).code (ofHorn t)) (.pair (.num a) (.num b)))) (.pair (.num a) (.num b))) = _
  rw [h]
  exact solve_eval t a b

theorem positive_pairs : Member (presentation positive).pairs := by
  apply member_of_program single
  rintro ⟨x,i,j⟩ ⟨hx,hi,hj⟩
  exact single_eval x hx i hi j hj

end ModalEL.FP.Full
