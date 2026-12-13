import ModalDL.Presence.Persistence
import ModalDL.OWL.Upper

/-! Polynomial tree programs on the original, binary input encoding.
Each class traversal uses its recursively computed children at most once. -/
namespace ModalDL.Presence.Program
open Time Time.Prog Time.Compiler DL OWL
variable {s : Sig}

def here := leaf 1 (num 0)
def skipAbsent (c : Prog) := Build.neg (Build.andC here (Build.neg c))

def step : Prog :=
  let ordinary := node tree.left first second
  let endpoint := node tree.left (Build.andC here first) (num 0)
  let conditional := node tree.left (skipAbsent first) (num 0)
  let value := Build.someC payload.left (Build.andC here (leaf 3 (array [payload.right])))
  let predicate := tests opcode 1 (leaf 1 (bin .add payload (num 1)))
    (tests opcode 13 value (tests opcode 15 conditional
      (tests opcode 6 endpoint (tests opcode 7 endpoint ordinary))))
  tests opcode 0 here (tests opcode 12 tree (tests opcode 4 ordinary
    (tests opcode 5 ordinary (tests opcode 14 ordinary (tests opcode 10 ordinary
      (tests opcode 11 ordinary (Build.andC here predicate)))))))

set_option maxHeartbeats 1200000 in
theorem step_eval (c : Concept s) :
    sweep step.run (.num 0) (Code.concept c) = Code.concept (body c) := by
  have z : sweep step.run (.num 0) (.num 0) = .num 0 := rfl
  have := Nat.log2_le_self 1
  have := Nat.log2_le_self 3
  have := Nat.log2_le_self 4
  have := Nat.log2_le_self 5
  have := Nat.log2_le_self 6
  induction c <;> simp only [Code.concept,Enc.unary,Enc.leaf]
  all_goals
    first
    | rename_i ih jh; refine sweep_node _ _ _ _ _ _ _ _ ih jh rfl ?_
    | rename_i ih; refine sweep_node _ _ _ _ _ _ _ _ ih z rfl ?_
    | refine sweep_node _ _ _ _ _ _ _ _ z z rfl ?_
  case' atom i => have := D.log_sum i 1
  all_goals
    simp only [body,whenHere,E,Code.concept,Enc.leaf,Enc.unary,D.node,
      D.seq,budget,D.tag,D.mass] <;> omega

def applyGuard (c : Prog) := Build.andC here (after (fold step) (both (num 0) c))

theorem applyGuard_eval (c : Concept s) {x p} (h : Prog.run p x = Code.concept c) :
    (applyGuard p).run x = Code.concept (guard c) := by
  rw [applyGuard,Build.andC,run_node,run_after,run_both,h]
  exact pair_congr rfl (pair_congr rfl (step_eval c))

def guardList (cs : Prog) := map cs (applyGuard current)

theorem guardList_eval (cs : List (Concept s)) {x p} (h : Prog.run p x = D.seq Code.concept cs) :
    (guardList p).run x = D.seq Code.concept (cs.map guard) :=
  map_to h (fun c _ => applyGuard_eval c rfl)

def inclusion (c e : Prog) := both (tag 0) (array [c,e])
def functional (r : Prog) := inclusion here (unary 7 (both (num 1) (both (num 1) r)) here)

def law : Prog :=
  let k := Builder.typeOf copy
  let p := Builder.args copy
  let g := applyGuard copy.right.left
  tests k 3 (both (tag 3 (bin .add p (num 1))) (guardList copy.right)) <|
  tests k 8 (inclusion (Build.andC here (Build.someC p here)) g) <|
  tests k 9 (inclusion here (Build.onlyC p (skipAbsent g))) <|
  tests k 10 (functional p) <|
  tests k 11 (functional (Builder.inv p)) <|
  tests k 20 (both copy.left (array [skipAbsent g])) <|
  both copy.left (guardList copy.right)

theorem law_eval (l : Law s) :
    law.run (Code.law l) = Code.law (lower l) := by
  have visit := guardList_eval l.roots (x:=Code.law l) (p:=copy.right) rfl
  cases l <;> try exact pair_congr rfl visit
  case inverseFunctional r => cases r <;> rfl
  case functional => rfl
  case domain r c =>
    exact pair_congr rfl (pair_congr rfl (pair_congr (applyGuard_eval c (p:=copy) rfl) rfl))
  case range r c =>
    exact pair_congr rfl (pair_congr rfl (pair_congr (unary_congr (condition c)) rfl))
  case dataDomain p c =>
    exact pair_congr rfl (pair_congr (condition c) rfl)
where
  unary_congr {a b : D} {k t : D} (h : a = b) :
      D.node k a t = D.node k b t := pair_congr rfl (pair_congr h rfl)
  condition (c : Concept s) :
      (skipAbsent (applyGuard copy)).run (Code.concept c) =
        Code.concept (whenHere (guard c)) :=
    unary_congr (pair_congr rfl (pair_congr rfl (unary_congr (applyGuard_eval c (p:=copy) rfl))))

def fact := both copy.left (guardList copy.right)

theorem fact_eval (a : Fact s) : fact.run (Code.fact a) = Code.fact (actual a) := by
  have h := guardList_eval a.roots (x:=Code.fact a) (p:=copy.right) rfl
  cases a <;> exact pair_congr rfl h

def persons (sig : Prog) :=
  append (map sig.left (tag 0 current)) (map sig.right.left (tag 1 current))

theorem persons_eval {p x} (h : Prog.run p x = Enc.sig s) :
    (persons p).run x = D.seq Enc.person (people s) := by
  refine app_eval (map_to (a:=Enc.fin) ?_ (fun _ _ => rfl)) (map_to (a:=Enc.fin) ?_ (fun _ _ => rfl))
  · rw [run_left,h]; rfl
  · rw [run_left,run_right,h]; rfl

def document : Prog :=
  let nonempty := inclusion Build.top (Build.someC (tag 2) here)
  let presence := map (persons copy.left) (both (tag 0 current) (array [here]))
  both copy.left (both (both nonempty (map copy.right.left (after law current)))
    (append presence (map copy.right.right (after fact current))))

theorem document_eval (o : Document s) :
    document.run (Code.document o) = Code.document (compile o) := by
  refine pair_congr rfl (pair_congr (pair_congr rfl ?_) (app_eval ?_ ?_))
  · exact map_to (a:=Code.law) rfl (fun l _ => law_eval l)
  · exact map_to (persons_eval rfl) (fun _ _ => rfl)
  · exact map_to (a:=Code.fact) rfl (fun a _ => fact_eval a)

def relativeStep : Prog :=
  let dia := Build.andC Build.top first
  let box := Build.orC (Build.neg Build.top) first
  node tree.left (tests opcode 10 dia (tests opcode 11 box first)) second

set_option maxHeartbeats 800000 in
theorem relativeStep_eval (c : Concept s) :
    sweep relativeStep.run (.num 0) (Code.concept c) = Code.concept (relative c) := by
  have z : sweep relativeStep.run (.num 0) (.num 0) = .num 0 := rfl
  have := Nat.log2_le_self 4
  have := Nat.log2_le_self 5
  have := Nat.log2_le_self 14
  induction c <;> simp only [Code.concept,Enc.unary,Enc.leaf]
  all_goals
    first
    | rename_i ih jh; refine sweep_node _ _ _ _ _ _ _ _ ih jh rfl ?_
    | rename_i ih; refine sweep_node _ _ _ _ _ _ _ _ ih z rfl ?_
    | refine sweep_node _ _ _ _ _ _ _ _ z z rfl ?_
  all_goals
    simp only [relative,Code.concept,Enc.leaf,Enc.unary,D.node,
      D.seq,budget,D.tag,D.mass] <;> omega

def applyRelative (c : Prog) := after (fold relativeStep) (both (num 0) c)

theorem applyRelative_eval (c : Concept s) {x p} (h : Prog.run p x = Code.concept c) :
    (applyRelative p).run x = Code.concept (relative c) := by
  rw [applyRelative,run_after,run_both,h]
  exact relativeStep_eval c

def persistent :=
  let laws := map (persons copy.left)
    (inclusion Build.top (leaf 13 (both (tag 2) current)))
  let visit := both current.left (map current.right (applyRelative current))
  both copy.left (both (append laws (map copy.right.left visit)) (map copy.right.right visit))

theorem persistent_eval (o : Document s) :
    persistent.run (Code.document o) = Code.document (persist o) := by
  refine pair_congr rfl (pair_congr (app_eval (map_to (persons_eval rfl)
    (fun _ _ => rfl)) ?_) ?_)
  · refine map_to (a:=Code.law) rfl ?_
    intro l _
    have p : Code.payload (relativeLaw l) = Code.payload l := by cases l <;> rfl
    simp only [Code.law,p,relative_roots]
    exact pair_congr rfl (map_to (a:=Code.concept) rfl (fun c _ => applyRelative_eval c rfl))
  · refine map_to (a:=Code.fact) rfl ?_
    intro a _
    have p : Code.assertion (relativeFact a) = Code.assertion a := by cases a <;> rfl
    simp only [Code.fact,p,relative_facts]
    exact pair_congr rfl (map_to (a:=Code.concept) rfl (fun c _ => applyRelative_eval c rfl))

def ask (p : Prog) : Kind → Prog
  | .consistency => p
  | .satisfiability => applyGuard p
  | .instanceOf => both p.left (applyGuard p.right)
  | .subclass => both (applyGuard p.left) (applyGuard p.right)

theorem ask_eval {p x} (q : Ask s) (h : Prog.run p x = Code.question q) :
    (ask p q.kind).run x = Code.question (question q) := by
  cases q with
  | consistency => exact h
  | satisfiability c => exact applyGuard_eval c h
  | instanceOf a c =>
    rw [Ask.kind,ask,run_both,run_left,h,applyGuard_eval c (by rw [run_right,h]; rfl)]
    rfl
  | subclass c e =>
    rw [Ask.kind,ask,run_both,applyGuard_eval c (by rw [run_left,h]; rfl),
      applyGuard_eval e (by rw [run_right,h]; rfl)]
    rfl

def back (p : Prog) : Kind → Prog
  | .consistency => p
  | .satisfiability => applyRelative p
  | .instanceOf => both p.left (applyRelative p.right)
  | .subclass => both (applyRelative p.left) (applyRelative p.right)

theorem back_eval {p x} (q : Ask s) (h : Prog.run p x = Code.question q) :
    (back p q.kind).run x = Code.question (relativeAsk q) := by
  cases q with
  | consistency => exact h
  | satisfiability c => exact applyRelative_eval c h
  | instanceOf a c =>
    rw [Ask.kind,back,run_both,run_left,h,applyRelative_eval c (by rw [run_right,h]; rfl)]
    rfl
  | subclass c e =>
    rw [Ask.kind,back,run_both,applyRelative_eval c (by rw [run_left,h]; rfl),
      applyRelative_eval e (by rw [run_right,h]; rfl)]
    rfl

end ModalDL.Presence.Program
