import ModalDL.OWL.Export

namespace ModalDL.OWL.Objects
open DL Time Time.Prog Time.Compiler Time.Lowering
variable (b : Lower.Batch) (l : Level) (d : Directories) (i : Fin b.count)

def file (fs : List (Fact b.sig)) : InputFile :=
  ⟨.num 0,b.sig,document b fs,auxiliary l b.sig⟩

theorem supplied (h : permitted l b) (fs) : (file b l fs).supplied l := by
  unfold InputFile.supplied file
  simp only [role_eq]
  exact auxiliary_ready (fun e => b.no_chains (h.2 e))

theorem file_code {fs p} (h : Prog.run p (Enc.batch b) = .seq Code.fact fs) :
    (augment l (render combine p)).run (Enc.batch b) = (file b l fs).code := by
  have g := render_eval b _ (combine_eval b) h
  cases l with
  | double => exact g
  | single =>
    rw [augment,run_both,g,emptyBank_eval b.sig (by simp [g,Code.document,Enc.sig])]
    rfl

theorem plain_model (f : Frame b.sig (d (.num 0)).map) :
    (document b []).models (d (.num 0)) f ↔ DL.Valid b.ontology.input f := by
  rw [doc_truth]; simp

theorem file_consistent (h : permitted l b) : (file b l []).consistent d := by
  obtain ⟨f,hf⟩ := b.consistent (d (.num 0)).map h.1
  exact ⟨f,(plain_model b d f).mpr hf⟩

def facts : Kind → List (Fact b.sig)
  | .consistency => [.member (.inl b.ask) (.atom (b.yes i))]
  | _ => []

def question : Kind → Ask b.sig
  | .consistency => .consistency
  | .satisfiability => .satisfiability (.atom (b.yes i))
  | .instanceOf => .instanceOf b.ask (.atom (b.no i))
  | .subclass => .subclass (.atom (b.yes i)) (.atom (b.no i))

def problem (k : Kind) : Problem := ⟨file b l (facts b i k),question b i k⟩

theorem legal (h : permitted l b) (k) : (problem b l i k).legal l k := by
  refine ⟨by cases k <;> rfl,doc_profile b (facts b i k) h.1 (question b i k).operands ?_,
    supplied b l h _⟩
  cases k <;> simp [question,Ask.operands,facts,Fact.roots,Concept.parts,Concept.safeAt]

theorem model_force (f : Frame b.sig (d (.num 0)).map) :
    (document b (facts b i .consistency)).models (d (.num 0)) f ↔
      DL.Valid (b.force i).input f := by
  rw [doc_truth]
  simp [DL.Valid,Lower.Batch.force,Ontology.actual,Required,facts,Fact.holds,truth,
    Lower.Batch.ontology,view,eval,Lower.Batch.G]
  intro _
  exact forall_congr' fun _ => ⟨fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩,
    fun h => ⟨h.roles,h.datas,h.sub,h.keys⟩⟩

theorem answer (k) :
    (problem b l i k).answer d ↔ (request b l i k).answer (interpretation d) := by
  cases k with
  | consistency => exact exists_congr fun f => model_force b d i f
  | satisfiability => exact exists_congr fun f => and_congr (plain_model b d f) Iff.rfl
  | instanceOf | subclass =>
    exact forall_congr' fun f => imp_congr (plain_model b d f) Iff.rfl

theorem correct (h : permitted l b) (k) :
    (b.item i).positive ↔ (witness d l k).yes (problem b l i k) :=
  (request_correct b l (interpretation d) i h k).trans
    (iff_of_eq (congrArg k.witness (propext (answer b l d i k).symm)))

theorem consistent (h : permitted l b) {k} (g : k ≠ .consistency) :
    (problem b l i k).consistent d := by
  cases k <;> first | contradiction | exact file_consistent b l d h

def assertG (j : Prog) : Kind → Prog
  | .consistency => array [both (tag 0 (tag 0 freshName)) (array [exprG j])]
  | _ => num 0

def make (l : Level) (j : Prog) (k : Kind) :=
  both (num 0) (both (augment l (render combine (assertG j k))) (statement j k))

theorem make_eval (k) {j} (h : Prog.run j (Enc.batch b) = Enc.fin i) :
    (make l j k).run (Enc.batch b) = (problem b l i k).code := by
  obtain ⟨u,v⟩ := class_eval b i h
  have z : (assertG j k).run (Enc.batch b) = .seq Code.fact (facts b i k) := by
    cases k <;> simp only [assertG,run_array_cons,run_both,run_tag,fresh_eval,u] <;> rfl
  rw [make,run_both,run_both,file_code b l z]
  refine pair_congr rfl (pair_congr rfl ?_)
  cases k <;> simp only [statement,run_both,run_num,u,v,fresh_eval] <;> rfl

def emit (l : Level) (k : Kind) := after (make l (num 0) k) (array [copy])

theorem emit_eval (a : Lower.Seed) (k) :
    (emit l k).run (Enc.seed a) = (problem (oneInput a) l (0 : Fin 1) k).code :=
  make_eval (oneInput a) l (0 : Fin 1) k (j:=num 0) rfl

end ModalDL.OWL.Objects
