import ModalDL.Outer.Program
import ModalDL.Direct.Questions
import ModalDL.Data.Change
import ModalDL.OWL.Oracle

/-! The ordinary OWL front end preserves coordinates as it adds or
removes definitions. Keep shared coordinates through the four tests. -/
namespace ModalDL.Outer
open DL OWL Time
variable {s : Sig} {d : Directory}

def model (o : Document s) (d : Directory) (f : Frame s d.map) :=
  f.Shared ∧ o.models d f

def answer (o : Document s) (d : Directory) : Ask s → Prop
  | .consistency => ∃ f, model o d f
  | .satisfiability c => ∃ f, model o d f ∧ ∃ x, truth d f c f.point x
  | .instanceOf a c => ∀ f, model o d f → truth d f c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∀ f, model o d f → ∀ w x, truth d f c w x → truth d f e w x

theorem witness (o : Document s) (d : Directory) (q : Ask s) :
    q.kind.witness (answer o d q) ↔ ∃ f, model o d f ∧ Direct.Surface.goal d f q := by
  cases q <;> simp only [Ask.kind,Kind.witness,answer,Direct.Surface.goal,id_eq,and_true,
    Classical.not_forall,not_imp,exists_prop]

private def need {dm} (f : Frame s dm) : Question s → Prop
  | .consistency => True
  | .satisfiability c => ∃ x, eval f c f.point x
  | .instanceOf a c => ¬eval f c f.point ((f.loc f.point).rigid a)
  | .subclass c e => ∃ w x, eval f c w x ∧ ¬eval f e w x

private theorem test_iff (o : Ontology s) (q : Question s) {dm} (f : Frame s dm) :
    (Valid (q.test o) f ∧ ∃ w, Required (view f w) (q.test o).there) ↔
      Valid o.input f ∧ need f q := by
  have z : Nonempty f.World := ⟨f.point⟩
  have laws (a b : List (Expr s)) (w : f.World) :
      Laws {o.input with here := a, there := b} (f.loc w) (view f w) ↔
      Laws o.input (f.loc w) (view f w) :=
    ⟨fun k => ⟨k.roles,k.datas,k.sub,k.keys⟩,fun k => ⟨k.roles,k.datas,k.sub,k.keys⟩⟩
  cases q <;> simp only [Question.test,Ontology.counter,Ontology.outside,Ontology.actual,Valid,laws]
  all_goals simp [Required,view,need,o.noGoal,eval,Local.rigid,and_assoc,and_comm,and_left_comm]

theorem iff_answer (o : Document s) (q : Ask s) (d : Directory) :
    holds (Size.taskFor o q) d.map ↔ q.kind.witness (answer o d q) := by
  rw [witness]
  have add {f : Frame s d.map} (h : o.models d f) := o.extend h (q.incl o)
  have get {f : Frame s d.map} (h : Valid (q.ontology o).input f) := o.recover (q.incl o) h
  unfold holds Size.taskFor
  simp only [test_iff]
  constructor
  · rintro ⟨f,t,h,k⟩
    refine ⟨assign f (project f),⟨t,get h⟩,?_⟩
    have back (c) (hc : c ∈ q.operands) :=
      project_ref (rs:=q.roots o) ((o.split _ _).mp h).1 c (root_mem (List.mem_append_right _ hc))
    cases q with
    | consistency => trivial
    | satisfiability c => exact exists_congr (fun x => back c (by simp [Ask.operands]) _ x) |>.mp k
    | instanceOf a c => exact (not_congr (back c (by simp [Ask.operands]) _ _)).mp k
    | subclass c e =>
      obtain ⟨w,x,hx,he⟩ := k
      exact ⟨w,x,(back c (by simp [Ask.operands]) _ _).mp hx,
        (not_congr (back e (by simp [Ask.operands]) _ _)).mp he⟩
  · rintro ⟨f,⟨t,h⟩,k⟩
    refine ⟨assign f (extension d f (q.tab o)),t,add h,?_⟩
    have put (c) (hc : c ∈ q.operands) :=
      extension_ref f (q.tab o) c (root_mem (List.mem_append_right _ hc))
    cases q with
    | consistency => trivial
    | satisfiability c => exact exists_congr (fun x => put c (by simp [Ask.operands]) _ x) |>.mpr k
    | instanceOf a c => exact (not_congr (put c (by simp [Ask.operands]) _ _)).mpr k
    | subclass c e =>
      obtain ⟨w,x,hx,he⟩ := k
      exact ⟨w,x,(put c (by simp [Ask.operands]) _ _).mpr hx,
        (not_congr (put e (by simp [Ask.operands]) _ _)).mpr he⟩

theorem objects (h : s.props=0) (o : Document s) (q : Ask s) (d e : Directory) :
    answer o d q ↔ answer o e q := by
  have move (a b : Directory) : holds (Size.taskFor o q) a.map → holds (Size.taskFor o q) b.map :=
    fun ⟨f,t,v⟩ => ⟨ObjectOnly.changeMap _ f,t,ObjectOnly.transfer_at h _ _ f v⟩
  have w := (iff_answer o q d).symm.trans ((Iff.intro (move d e) (move e d)).trans (iff_answer o q e))
  cases q <;> simp only [Ask.kind,Kind.witness,id_eq] at w
  all_goals first | exact w | simpa using not_congr w

def problem (d : Directories) (l : Level) (k : Kind) : Decision :=
  ⟨OWL.Problem,OWL.Problem.code,fun r => r.legal l k,
    fun r => k.witness (answer r.document (d r.schema) r.ask)⟩

theorem upper (d : Directories) (l : Level) (k : Kind) :
    (problem d l k).Reduces (ordinary (interpretation d) l) := by
  refine ⟨Prog.after (Program.decide l k) (Builder.decide l k),?_⟩
  intro r h
  refine ⟨translate r.compile,legal (r.profile h) _,?_,?_⟩
  · rw [Prog.run_after]
    exact (congrArg _ (r.run h)).trans (Program.decide_eval _ _ (r.profile h))
  · exact h.1 ▸ (iff_answer r.document r.ask (d r.schema)).symm.trans
      (reduce_correct _ _)

end ModalDL.Outer
