import ModalDL.Time.Batch

namespace ModalDL.Time.Lowering
open DL Lower Roles Prog
variable (b : Batch) (i : Fin b.count)

def G := leaf 1 (index current count.outer (num 0))
def H := leaf 1 (index current count.outer (num 1))
def oldRoles := item.right.left
def oldSubs := item.right.right.left
def goal := embed current count.outer item.right.right.right

def gcis :=
  let notG := Build.neg G
  let whole := Build.neg (unary 6 (tag 2) notG)
  let has := unary 6 (tag 2) (Build.andC G goal)
  let guards := array [both G whole,both G has,both H notG,both notG H]
  let f := embed current.outer count.outer.outer
  append guards (map oldSubs (both (Build.andC G.outer (f current.left)) (f current.right)))

def rules := map oldRoles (law current.outer count.outer.outer current)
def combine :=
  both signature (Compiler.assemble (bind items rules) (num 0) (bind items gcis) (num 0)
    (num 0) (num 0))

def row := D.pair (Enc.batch b) (Enc.fin i)

theorem yes_eval : G.run (row b i) = Enc.expr (b.G i) := by
  rw [G,run_leaf,row,index_eval b i (k:=0) rfl (len_eval b i) rfl]; rfl

theorem no_eval : H.run (row b i) = Enc.expr (b.H i) := by
  rw [H,run_leaf,row,index_eval b i (k:=1) rfl (len_eval b i) rfl]; rfl

theorem goal_eval :
    goal.run (row b i) = Enc.expr ((b.symbols i).embed (b.item i).goal) := by
  exact embed_eval b i _ rfl (len_eval b i) (by simp [row,item_eval,Enc.seed])

theorem gates_eval :
    gcis.run (row b i) = D.seq (Enc.pairOf Enc.expr) (b.gates i) := by
  unfold gcis Batch.gates
  refine app_eval ?_ (map_to (a:=Enc.pairOf Enc.bare) ?_ ?_)
  · simp only [run_array_cons,run_array_nil,run_both,Build.neg,Build.andC,run_node,run_unary,
      yes_eval,no_eval,goal_eval]
    rfl
  · simp [row,oldSubs,item_eval,Enc.seed]
  · intro p _
    have e := len_eval b i
    rw [run_both,Build.andC,run_node,run_outer,yes_eval,
      embed_eval b i p.1 rfl (by rw [run_outer]; exact e) rfl,
      embed_eval b i p.2 rfl (by rw [run_outer]; exact e) rfl]
    rfl

theorem rules_eval : rules.run (row b i) = D.seq Enc.roleLaw (b.rules i) := by
  unfold rules Batch.rules
  refine map_to (a:=Enc.roleLaw) (by simp [oldRoles,row,item_eval,Enc.seed]) ?_
  exact fun r _ => law_eval b i r rfl (by rw [run_outer]; exact len_eval b i) rfl

theorem combine_eval : combine.run (Enc.batch b) = Enc.input b.ontology.input := by
  have r := bind_to (b:=Enc.roleLaw) (k:=b.rules) (f:=rules) (items_eval b) (fun i _ => rules_eval b i)
  have k := bind_to (b:=Enc.pairOf Enc.expr) (k:=b.gates) (f:=gcis)
    (items_eval b) (fun i _ => gates_eval b i)
  simp only [combine,Compiler.assemble,run_both,sig_eval,r,k]
  rfl

def pairs := append (map items (index current count.outer (num 0)))
  (map items (index current count.outer (num 1)))

theorem pairs_eval : pairs.run (Enc.batch b) = .seq D.num b.names := by
  exact app_eval (map_to (items_eval b) (fun i _ => index_eval b i rfl (len_eval b i) rfl))
    (map_to (items_eval b) (fun i _ => index_eval b i rfl (len_eval b i) rfl))

end ModalDL.Time.Lowering
