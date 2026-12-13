import ModalDL.OWL.Project
import ModalDL.Short.Bounds

/-! The function problem with the input file alone. Compute every
ordered pair of class names in the logical document. -/
namespace ModalDL.OWL.AllClasses
open DL Time Prog FunctionProblem
variable {d : Directories} {l : Level} {P Q : InputFile → Prop}

noncomputable def selected (d : Directories) (P : InputFile → Prop) : FunctionProblem :=
  ⟨Vocabulary,Vocabulary.code,fun h => P h.toInputFile,fun h => h.matrix d⟩

noncomputable def full (d : Directories) (P : InputFile → Prop) : FunctionProblem :=
  ⟨InputFile,input,P,fun f => (all f).matrix d⟩

theorem up (legal : ∀ h : Vocabulary, P h.toInputFile → h.legal l) :
    (full d P).Metric (selected d P) := by
  refine ⟨augment l,copy.right,?_⟩
  intro f g
  exact ⟨all f,g,augment_eval (f:=f) (legal (all f) g).2,rfl⟩

theorem down (legal : ∀ h : Vocabulary, P h.toInputFile → h.legal l)
    (extend : ∀ h : Vocabulary, P h.toInputFile → Q (declare h)) :
    (selected d P).Metric (full d Q) := by
  refine ⟨expand l,project l,?_⟩
  intro h g
  exact ⟨declare h,extend h g,expand_eval h (legal h g),project_eval h d (legal h g)⟩

theorem transfer {k : Level} (legal : ∀ h : Vocabulary, P h.toInputFile → h.legal l)
    (extend : ∀ h : Vocabulary, P h.toInputFile → P (declare h))
    (c : ParallelComplete k (selected d P)) : ParallelComplete k (full d P) :=
  ⟨c.1.pull (up legal),c.2.push (down legal extend)⟩

def profile (l : Level) (f : InputFile) := (all f).legal l

theorem complete (c : Bounds d l) :
    ParallelComplete l (full d (profile l)) ∧
    ParallelComplete l (full d (fun f => profile l f ∧ f.consistent d)) := by
  constructor
  · exact transfer (l:=l) (fun _ => id) (fun h g => allowed h g) c.hierarchy
  · exact transfer (l:=l) (fun _ g => g.1) (fun h g =>
      ⟨allowed h g.1,(consistency h d).mpr g.2⟩) c.promised_hierarchy

def objectProfile (d : Directories) (l : Level) (b : Bool) (f : InputFile) :=
  profile l f ∧ f.sig.props=0 ∧ (b=true → f.consistent d)

theorem objects (d : Directories) (l : Level) (b : Bool) :
    ParallelComplete l (full d (objectProfile d l b)) :=
  transfer (l:=l) (fun _ g => g.1) (fun h g =>
    ⟨allowed h g.1,g.2.1,fun e => (consistency h d).mpr (g.2.2 e)⟩)
    (ObjectOnly.classification d l b)

def family (d : Directories) (P : Short.Family) (b : Bool) (f : InputFile) :=
  profile .double f ∧ P f.sig f.document ∧ (b=true → f.consistent d)

def basic : Short.Family := fun s o => s.props=0 ∧ o.laws.flatMap Law.roles=[]

theorem basic_present : Short.Presentation basic where
  compile := by
    obtain ⟨p,g⟩ := Short.presentation.compile
    refine ⟨p,fun s o h => g s o ?_⟩
    exact Short.presentation.contains s o h.1 h.2
  contains := fun _ _ u v => ⟨u,v⟩

theorem polynomial {F} (p : Short.Presentation F) (c : Short.Bounds F d) (b : Bool) :
    ParallelComplete .single (full d (family d F b)) := by
  refine ⟨(c.hierarchy b).1.pull (up (l:=.double) (fun _ g => g.1)),?_⟩
  have h := ((Short.object_only basic_present d).hierarchy b).2
  refine h.push (down (l:=.double) (P:=family d (Short.objects basic) b) (fun _ g => g.1) ?_)
  intro x g
  refine ⟨allowed x g.1,p.contains _ _ g.2.1.2 ?_,fun e =>
    (consistency x d).mpr (g.2.2 e)⟩
  rw [roles]
  exact g.2.1.1.2

theorem chainless (d : Directories) (b : Bool) :
    ParallelComplete .single (full d (family d (Short.objects Short.chainless) b)) :=
  polynomial Short.presentation.objects (Short.chainless_objects d) b

end ModalDL.OWL.AllClasses
