import ModalDL.Time.Collect

namespace ModalDL.Time.Compiler
open DL Prog
variable {s : Sig} {I : Type}

def slot (table arg : Prog) :=
  let i := bin .index arg table
  test i (op .length table) (unary 4 (num 0) (leaf 0)) (leaf 2 i)

theorem slot_eval {table arg : Prog} {x : D} {tab : List (Expr s)} {c}
    (ht : table.run x = .seq Enc.expr tab) (hc : arg.run x = Enc.expr c) :
    (slot table arg).run x = Enc.plain (index tab c) := by
  simp only [slot,run_test,run_leaf,run_num,run_bin,run_op,ht,hc,Op.run,D.list_seq,D.fst,D.snd,
    idx_map _ Enc.expr_inj,List.length_map,D.num.injEq]
  by_cases h : c ∈ tab
  · have ne := Nat.ne_of_lt (List.idxOf_lt_length h)
    rw [if_neg ne,index,dif_pos h]; rfl
  · rw [if_pos (List.idxOf_eq_length h),index,dif_neg h]; rfl

theorem slot_mass (tab : List (Expr s)) (c) :
    (Enc.plain (index tab c)).mass ≤ 28 + (D.seq Enc.expr tab).mass := by
  have h := D.seq_length Enc.expr tab
  have i := Nat.log2_le_self (tab.idxOf c)
  have := Nat.log2_le_self 4
  have := Nat.log2_le_self 2
  rw [index]; split
  · rename_i e
    have := List.idxOf_lt_length e
    simp only [Enc.plain,Enc.term,Enc.leaf,Enc.fin,D.node,D.tag,D.mass,Nat.log2_zero]
    omega
  · simp only [Term.bot,Enc.plain,Enc.term,Enc.unary,Enc.leaf,D.node,D.tag,D.mass,Nat.log2_zero]
    omega

def substitute : Prog :=
  let arg := tree.right.left
  tests opcode 10 (slot env arg)
    (tests opcode 11 (unary 4 (num 0) (slot env (unary 4 (num 0) arg)))
      (node tree.left first second))

theorem unchanged (k : Nat) (h : k ≠ 10) (g : k ≠ 11) (u p x y a b : D)
    (l : sweep substitute.run u x = a) (r : sweep substitute.run u y = b) :
    sweep substitute.run u (.node (.tag k p) x y) = .node (.tag k p) a b := by
  apply sweep_node _ _ _ _ _ _ _ _ l r
  · simp [substitute,opcode,tree,first,second,frame,D.node,D.tag,h,g]
  · simp only [budget,D.node,D.mass]
    omega

theorem dia_leaf (tab : List (Expr s)) (c : Expr s) :
    sweep substitute.run (.seq Enc.expr tab) (Enc.expr c.dia) = Enc.plain (index tab c) := by
  change sweep _ _ (.node (.tag 10) (Enc.expr c) (.num 0)) = _
  apply sweep_node _ _ _ _ _ _ _ _ rfl rfl
  · rw [substitute,run_tests,if_pos (by rfl)]
    exact slot_eval rfl rfl
  · have := slot_mass tab c
    have := (D.seq Enc.expr tab).pos
    unfold budget; omega

theorem box_leaf (tab : List (Expr s)) (c : Expr s) :
    sweep substitute.run (.seq Enc.expr tab) (Enc.expr c.box) =
      Enc.plain (.neg (index tab c.neg)) := by
  change sweep _ _ (.node (.tag 11) (Enc.expr c) (.num 0)) = _
  apply sweep_node _ _ _ _ _ _ _ _ rfl rfl
  · rw [substitute,run_tests,if_neg (by
      change D.num 11 ≠ .num 10
      simp),run_tests,if_pos (by rfl),run_unary]
    exact congrArg (Enc.unary 4 (.num 0)) (slot_eval (tab:=tab) (c:=c.neg) rfl rfl)
  · have := slot_mass tab c.neg
    have := (D.seq Enc.expr tab).pos
    have := Nat.log2_le_self 4
    change (Enc.unary 4 (.num 0) (Enc.plain (index tab c.neg))).mass ≤ _
    simp only [Enc.unary,D.node,D.tag,D.mass,Nat.log2_zero,budget]
    omega

theorem substitute_eval (tab : List (Expr s)) (c : Expr s) :
    sweep substitute.run (.seq Enc.expr tab) (Enc.expr c) = Enc.plain (flat tab c) := by
  have z : sweep substitute.run (.seq Enc.expr tab) (.num 0) = .num 0 := rfl
  induction c with
  | modal k c =>
    cases k
    · exact dia_leaf tab c
    · exact box_leaf tab c
  | label a => exact nomatch a
  | conj a b ih jh => exact unchanged 5 (by decide) (by decide) _ _ _ _ _ _ ih jh
  | neg c ih => exact unchanged 4 (by decide) (by decide) _ _ _ _ _ _ ih z
  | ex r c ih => exact unchanged 6 (by decide) (by decide) _ _ _ _ _ _ ih z
  | ge k r c ih => exact unchanged 7 (by decide) (by decide) _ _ _ _ _ _ ih z
  | _ =>
    simp only [Enc.expr,Enc.term,Enc.leaf]
    apply unchanged _ (by decide) (by decide) _ _ _ _ _ _ z z

def replaceAt (table c : Prog) := after (fold substitute) (both table c)

theorem replace_eval {x} {table c : Prog} {tab : List (Expr s)} {a}
    (h : table.run x = .seq Enc.expr tab) (k : c.run x = Enc.expr a) :
    (replaceAt table c).run x = Enc.plain (flat tab a) := by
  rw [replaceAt,run_after,run_both,h,k]
  exact substitute_eval tab a

end ModalDL.Time.Compiler
