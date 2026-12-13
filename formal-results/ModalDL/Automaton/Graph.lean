import ModalDL.Automaton.Expression

namespace ModalDL.Regex.Emit
open DL Roles Time Time.Prog Time.Compiler
variable {A : Type} {f : A → D}

def arrow (p q : Prog) := both p (both (num 0) q)
def relabel (k : Nat) (xs : Prog) :=
  map xs (both (tag k current.left) (both current.right.left (tag k current.right.right)))

theorem relabel_eval {x} {xs : Prog} {g : Graph A} {k}
    (h : xs.run x = .seq (Enc.arc f id) g) :
    (relabel k xs).run x = D.seq (Enc.arc f id) (g.map (rename (fun p => .tag k p))) :=
  map_to h (fun _ _ => rfl)

def automatonStep :=
  let i := num 0
  let j := num 1
  let x := arrow i (tag 0 i)
  let y := arrow i (tag 1 i)
  let a := arrow (tag 0 j) j
  let b := arrow (tag 1 j) j
  let l := relabel 0 first
  let bothParts := append l (relabel 1 second)
  tests opcode 0 i <|
  tests opcode 1 (array [arrow i j]) <|
  tests opcode 2 (array [both i (both (tag 1 payload) j)]) <|
  tests opcode 3 (append (array [x,y,a,b]) bothParts) <|
  tests opcode 4 (append (array [x,arrow (tag 0 j) (tag 1 i),b]) bothParts) <|
  append (array [arrow i j,x,arrow (tag 0 j) i]) l

theorem alt_eval (f : A → D) (a b : E A) (z x y) :
    automatonStep.run (frame z (D.node (.tag 3) x y) (a.table f) (b.table f)) =
      (a.alt b).table f := by
  simp [automatonStep,opcode,tree,frame,D.node,D.tag]
  exact app_eval rfl (app_eval (relabel_eval (k:=0) rfl) (relabel_eval (k:=1) rfl))

theorem seq_eval (f : A → D) (a b : E A) (z x y) :
    automatonStep.run (frame z (D.node (.tag 4) x y) (a.table f) (b.table f)) =
      (a.seq b).table f := by
  simp [automatonStep,opcode,tree,frame,D.node,D.tag]
  exact app_eval rfl (app_eval (relabel_eval (k:=0) rfl) (relabel_eval (k:=1) rfl))

theorem star_eval (f : A → D) (a : E A) (z x y v) :
    automatonStep.run (frame z (D.node (.tag 5) x y) (a.table f) v) = a.star.table f := by
  simp [automatonStep,opcode,tree,frame,D.node,D.tag]
  exact app_eval rfl (relabel_eval (k:=0) rfl)

theorem graph_eval {n} (cost : ∀ a, (f a).mass ≤ n) (e : E A) (k : e.size ≤ n)
    {z} (pad : E.space n ≤ D.mass z) :
    sweep automatonStep.run z (e.code f) = e.table f := by
  have ok {e : E A} (k : e.size ≤ n) (t x y) : (e.table f).mass ≤ budget z t x y := by
    have a := e.table_cost f cost k
    unfold budget
    omega
  have nil : sweep automatonStep.run z (.num 0) = .num 0 := rfl
  induction e with
  | alt a b ih jh =>
    rw [E.size] at k
    exact sweep_node _ _ _ _ _ _ _ _ (ih (by omega))
      (jh (by omega))
      (alt_eval f a b z _ _) (ok (e:=a.alt b) k _ _ _)
  | seq a b ih jh =>
    rw [E.size] at k
    exact sweep_node _ _ _ _ _ _ _ _ (ih (by omega))
      (jh (by omega))
      (seq_eval f a b z _ _) (ok (e:=a.seq b) k _ _ _)
  | star a ih =>
    rw [E.size] at k
    exact sweep_node _ _ _ _ _ _ _ _ (ih (by omega))
      nil (star_eval f a z _ _ _) (ok (e:=a.star) k _ _ _)
  | _ =>
    simp only [E.code,Enc.leaf]
    refine sweep_node _ _ _ _ _ _ _ _ nil nil ?_ (ok k _ _ _)
    rfl

def machine (z x : Prog) :=
  both (num 0) (both (array [num 1]) (after (fold automatonStep) (both z x)))

theorem machine_eval {n} (cost : ∀ a, (f a).mass ≤ n) {x} {s z : Prog}
    {e : E A} (h : s.run x = e.code f) (k : e.size ≤ n) (pad : E.space n ≤ (z.run x).mass) :
    (machine z s).run x = Enc.automaton f e.machine id := by
  rw [machine,run_both,run_both,run_after,run_both,h]
  exact pair_congr rfl (pair_congr rfl (graph_eval cost e k pad))

end ModalDL.Regex.Emit
