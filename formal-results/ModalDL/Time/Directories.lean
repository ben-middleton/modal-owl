import ModalDL.Time.Emit

namespace ModalDL.Time.Compiler
open DL Prog
variable {s : Sig} {m n : Nat} {I : Type}

def names := copy.left.left
def anonymous := copy.left.right.left
def properties := copy.left.right.right.left
def fields := copy.left.right.right.right
def task := copy.right.left
def bodiesAt := copy.right.right
def slots := bin .range (op .length bodiesAt) bodiesAt
def body (rows i : Prog) := bin .get i rows

theorem names_eval (t : Flat s m) :
    names.run (Enc.flat t) = .seq Enc.fin (List.finRange s.names) := rfl
theorem slots_eval (t : Flat s m) :
    slots.run (Enc.flat t) = .seq Enc.fin (List.finRange m) := by
  have h := D.seq_length (fun i => Enc.plain (t.body i)) (List.finRange m)
  rw [List.length_finRange] at h
  rw [slots,run_bin,run_op]
  change Op.range.run (.pair (Op.length.run (.seq (fun i => Enc.plain (t.body i))
    (List.finRange m))) _) = Enc.directory m
  rw [seq_len,List.length_finRange,Op.run,D.fst,D.snd,D.number,Enc.directory_eq]
  exact congrArg D.indices (Nat.min_eq_left h)

theorem body_eval (t : Flat s m) (i : Fin m) {x : D} {a p : Prog}
    (ha : a.run x = .seq (fun i => Enc.plain (t.body i)) (List.finRange m))
    (hi : p.run x = Enc.fin i) :
    (body a p).run x = Enc.plain (t.body i) := by
  rw [body,run_bin,ha,hi,Op.run,D.fst,D.snd,D.list_seq]
  simp [Enc.fin,List.getElem?_eq_getElem,i.isLt]

def people := append (map names (tag 0 current)) (map anonymous (tag 1 current))
def props := both (num 0) (map fields (tag 1 current))
def guards :=
  bind names (bind names.outer (map props.outer.outer
    (both current.outer.outer (both current.outer current))))
def columns :=
  append (append (append (array [tag 0,tag 1]) (map names (tag 2 current)))
    (map slots (tag 3 current))) (map slots (tag 4 current))
def aligned := append (append (array [tag 2,tag 1]) (map people (tag 3 current)))
  (map properties (tag 0 current))

theorem people_eval (t : Flat s m) :
    people.run (Enc.flat t) = .seq Enc.person (Target.people s) :=
  app_eval (map_to (names_eval t) (fun _ _ => rfl))
    (map_to (a:=Enc.fin) rfl (fun _ _ => rfl))

theorem props_eval (t : Flat s m) :
    props.run (Enc.flat t) = .seq (Enc.prop (s:=s)) (Target.props s) :=
  pair_congr rfl (map_to (a:=Enc.fin) rfl (fun _ _ => rfl))

theorem guards_eval (t : Flat s m) :
    guards.run (Enc.flat t) = .seq Enc.guard (Target.guards s) := by
  unfold guards Target.guards
  refine bind_to (names_eval t) ?_
  intro i _
  refine bind_to (a:=Enc.fin) rfl ?_
  intro j _
  refine map_to (a:=Enc.prop) (by rw [run_outer,run_outer,props_eval]) ?_
  exact fun _ _ => rfl

theorem columns_eval (t : Flat s m) :
    columns.run (Enc.flat t) = .seq Enc.column (Address.columns s.names m) := by
  unfold columns Address.columns
  exact app_eval (app_eval (app_eval rfl (map_to (names_eval t) (fun _ _ => rfl)))
    (map_to (slots_eval t) (fun _ _ => rfl))) (map_to (slots_eval t) (fun _ _ => rfl))

theorem aligned_eval (t : Flat s m) :
    aligned.run (Enc.flat t) = .seq Enc.letter (Target.aligned s m) := by
  unfold aligned Target.aligned
  exact app_eval (app_eval rfl (map_to (people_eval t) (fun _ _ => rfl)))
    (map_to (a:=Enc.fin) rfl (fun _ _ => rfl))

def dataStep := tests opcode 9 (array [payload]) (append first second)

theorem tests_node (k) (g : k ≠ 9) (p x y : D) (a : I → D) (l r)
    (h : sweep dataStep.run (.num 0) x = .seq a l)
    (j : sweep dataStep.run (.num 0) y = .seq a r) :
    sweep dataStep.run (.num 0) (.node (.tag k p) x y) = .seq a (l++r) := by
  apply sweep_node _ _ _ _ _ _ _ _ h j
  · rw [dataStep,run_tests,if_neg (by change D.num k ≠ D.num 9; simp [g])]
    exact app_eval rfl rfl
  · have := D.seq_append a l r
    unfold budget; omega

theorem tests_eval (a : Plain s m) :
    sweep dataStep.run (.num 0) (Enc.plain a) = .seq Enc.test (Target.tests a) := by
  have z : sweep dataStep.run (.num 0) (.num 0) = .seq (@Enc.test s) [] := rfl
  induction a with
  | data u =>
    apply sweep_node _ _ (.tag 9 (Enc.test u)) _ _ _ _ _ z z
    · rfl
    · simp only [budget,D.node,D.tag,D.mass,Target.tests,D.seq]; omega
  | conj a b ih jh => exact tests_node 5 (by decide) _ _ _ _ _ _ ih jh
  | neg a ih | ge _ _ a ih | ex _ a ih =>
    unfold Enc.plain at ih
    simp only [Enc.plain,Enc.term,Enc.unary]
    rw [tests_node _ (by decide) _ _ _ _ _ _ ih z,List.append_nil]
    rfl
  | modal a => exact nomatch a
  | _ =>
    simp only [Enc.plain,Enc.term,Enc.leaf,Target.tests]
    apply tests_node _ (by decide) _ _ _ _ _ _ z z

def observed := bind (append (after rootTerms task) bodiesAt)
  (after (fold dataStep) (both (num 0) current))

theorem observed_eval (t : Flat s m) :
    observed.run (Enc.flat t) = .seq Enc.test (Target.observed t) := by
  unfold observed Target.observed
  refine bind_to (a:=Enc.plain) (app_eval ?_ ?_) (fun a _ => tests_eval a)
  · change rootTerms.run (Enc.task Enc.plain t.task) = _
    unfold rootTerms Task.roots
    refine app_eval (app_eval (app_eval rfl rfl) (app_eval ?_ ?_)) ?_
    · exact map_to (a:=Enc.pairOf Enc.plain) rfl (fun _ _ => rfl)
    · exact map_to (a:=Enc.pairOf Enc.plain) rfl (fun _ _ => rfl)
    · exact map_to (a:=Enc.key Enc.plain) rfl (fun _ _ => rfl)
  · rw [D.seq_map]; rfl

end ModalDL.Time.Compiler
