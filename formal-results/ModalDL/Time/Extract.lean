import ModalDL.Time.Hierarchy

namespace ModalDL.Time
open DL Lower Roles Decision FunctionProblem Prog

theorem cross_lookup {X Y : Type} {xs : List X} {ys : List Y} {i j x y}
    (a : xs[i]? = some x) (b : ys[j]? = some y) :
    (xs.flatMap fun u => ys.map (Prod.mk u))[i*ys.length+j]? = some (x,y) := by
  induction xs generalizing i with
  | nil => simp at a
  | cons z xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at a
      subst z
      have h := (List.getElem?_eq_some_iff.mp b).choose
      rw [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left
        (by rw [List.length_map]; exact h),List.getElem?_map,b]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at a
      rw [List.flatMap_cons,Nat.succ_mul,List.getElem?_append_right
        (by rw [List.length_map]; omega),List.length_map,
        show i*ys.length + ys.length + j - ys.length = i*ys.length + j by omega]
      exact ih a

namespace Lowering
variable (b : Batch) (l : Level) (d : Datatypes)

def classify : Classify := ⟨.num 0,b.sig,b.ontology,auxiliary l b.sig,b.names⟩

theorem permitted_class (g : permitted l b) :
    (consistentHierarchy d l).legal (classify b l) :=
  ⟨⟨b.profile g.1,auxiliary_ready (fun h => b.no_chains (g.2 h))⟩,b.consistent _ g.1⟩

def makeHierarchy (l : Level) := both (both (num 0) (augment l combine)) pairs

theorem make_eval : (makeHierarchy l).run (Enc.batch b) = (classify b l).code :=
  Compiler.pair_congr (Compiler.pair_congr rfl (augment_eval l _ (combine_eval b))) (pairs_eval b)

theorem position (i : Fin b.count) :
    (classify b l).pairs[i.val * (2*b.count) + (b.count + i.val)]? =
      some (b.yes i,b.no i) := by
  have z : (List.finRange b.count)[i.val]? = some i := by
    simp [List.getElem?_eq_getElem,i.isLt]
  have a : b.names[i.val]? = some (b.yes i) := by
    rw [Batch.names,List.getElem?_append_left (by simp),List.getElem?_map,z]
    rfl
  have c : b.names[b.count+i.val]? = some (b.no i) := by
    rw [Batch.names,List.getElem?_append_right (by simp),List.length_map,
      List.length_finRange,Nat.add_sub_cancel_left,List.getElem?_map,z]
    rfl
  have r := cross_lookup a c
  rw [b.names_length] at r
  exact r

def address (n i : Prog) := bin .add (bin .mul i (bin .mul (num 2) n)) (bin .add n i)
def extract := map (after items copy.left)
  (after flip (bin .get (address (after count copy.left.outer) current) copy.right.outer))

noncomputable def results := D.seq (fun i => bit (b.item i).positive) (List.finRange b.count)

theorem extract_eval (g : permitted l b) :
    extract.run (.pair (Enc.batch b) ((classify b l).matrix d)) = results b := by
  unfold extract results
  refine map_eval _ _ _ _ _ _ (items_eval b) ?_
  intro i _
  have eq : ¬(classify b l).entails d (b.yes i) (b.no i) ↔ (b.item i).positive :=
    b.query_sub (d (.num 0)) g.1 i
  have dual : (classify b l).entails d (b.yes i) (b.no i) ↔ ¬(b.item i).positive := by
    rw [← eq,Classical.not_not]
  rw [run_after,run_bin,address,run_bin,run_bin,run_bin,run_bin,run_num,
    run_after,run_outer,run_left,run_copy,D.fst,count_eval,run_current,run_outer,
    run_right,run_copy,D.snd]
  let h := classify b l
  change flip.run (Op.get.run (.pair (.num (i.val*(2*b.count)+(b.count+i.val))) (h.matrix d))) = _
  rw [Op.run,D.fst,D.snd,D.number,Classify.matrix,D.list_seq,List.getElem?_map]
  have z := position b l i
  change h.pairs[_]? = _ at z
  rw [z]
  exact flip_bit dual

end Lowering
end ModalDL.Time
