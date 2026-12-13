import ModalDL.Data.Change
import ModalDL.OWL.Complexity
import ModalDL.Paper

/-! Unconditional results for a numeric directory and for the object
language, under any directory. The latter is obtained by restricting
legal input signatures to zero ordinary data properties. -/
namespace ModalDL
open Time Decision FunctionProblem OWL

theorem numeric : Bounds Numeric.directory .single ∧ Bounds Numeric.directory .double :=
  combined _ Numeric.directory_member

theorem hard_complete (l : Level) : Complete l (hardInputs l) := by
  have g := ordinary_bounds Numeric.directory_member l
  exact ⟨g.upper.pull ((Time.lower _ l .consistency).trans (Time.upper ..)),g.lower⟩

/-- Equivalence for all languages, including on no-instances. -/
theorem Stack.within_iff (l : Level) (L : D → Prop) :
    Stack.Within l L ↔ Member l (language L) :=
  ⟨fun h => (hard_complete l).1.pull (Stack.reduces h),Stack.of_member⟩

namespace ObjectOnly
open Time.Lowering

def legal (d : Directories) (l : Level) (promise : Bool) (k : Kind) (x : OWL.Problem) :=
  x.legal l k ∧ x.sig.props=0 ∧ (promise=true → x.consistent d)

def decision (d : Directories) (l : Level) (b : Bool) (k : Kind) : Decision :=
  ⟨OWL.Problem,OWL.Problem.code,ObjectOnly.legal d l b k,fun r => r.answer d⟩

def witness (d : Directories) (l : Level) (b : Bool) (k : Kind) : Decision :=
  {decision d l b k with yes := fun r => k.witness (r.answer d)}

noncomputable def hierarchy (d : Directories) (l : Level) (b : Bool) : FunctionProblem :=
  ⟨Vocabulary,Vocabulary.code,
    fun h => h.legal l ∧ h.sig.props=0 ∧ (b=true → h.consistent d),fun h => h.matrix d⟩

variable (d : Directories) (l : Level)

theorem witnesses (b : Bool) (k : Kind) (skip : b=true → k≠.consistency) :
    Complete l (witness d l b k) := by
  have base := ordinary_bounds Numeric.directory_member l
  have high : (witness d l b k).Reduces (OWL.witness Numeric.directory l k) := by
    refine ⟨.copy,?_⟩
    intro x h
    refine ⟨x,h.1,rfl,iff_of_eq (congrArg k.witness (propext ?_))⟩
    exact answer h.2.1 _ _ _ _
  have low : (hardInputs l).Reduces (witness d l b k) := by
    refine ⟨Objects.emit l k,?_⟩
    intro a g
    have h := one_legal l g
    exact ⟨Objects.problem (oneInput a) l (0 : Fin 1) k,
      ⟨Objects.legal _ _ _ h k,rfl,fun e => Objects.consistent _ _ _ _ h (skip e)⟩,
      Objects.emit_eval l a k,Objects.correct (oneInput a) l d (0 : Fin 1) h k⟩
  exact ⟨base.upper.pull (high.trans (OWL.upper ..)),base.lower.push low⟩

theorem classification (b : Bool) : ParallelComplete l (hierarchy d l b) := by
  have base := ordinary_bounds Numeric.directory_member l
  have high : (hierarchy d l b).Metric (OWL.hierarchy Numeric.directory l) := by
    refine ⟨.copy,Prog.copy.right,?_⟩
    intro x h
    exact ⟨x,h.1,rfl,matrix x h.2.1 _ _⟩
  have low : (batchAnswers l).Metric (hierarchy d l b) := by
    refine ⟨Objects.buildHierarchy l,extract,?_⟩
    intro z h
    have g := Objects.vocabulary_legal z l d h
    exact ⟨Objects.vocabulary z l,⟨g.1,rfl,fun _ => g.2⟩,Objects.build_eval z l,
      Objects.extract_correct z l d h⟩
  exact ⟨(OWL.complexity base).hierarchy.1.pull high,(batch_hard base.lower).push low⟩

structure Bounds (d : Directories) (l : Level) : Prop where
  consistency : Complete l (decision d l false .consistency)
  satisfiability : ∀ b, Complete l (decision d l b .satisfiability)
  instanceOf : ∀ b, CoComplete l (decision d l b .instanceOf)
  subclass : ∀ b, CoComplete l (decision d l b .subclass)
  hierarchy : ∀ b, ParallelComplete l (hierarchy d l b)

theorem complexity : Bounds d l where
  consistency := witnesses d l false .consistency (by simp)
  satisfiability b := witnesses d l b .satisfiability (by simp)
  instanceOf b := co_iff.mpr (witnesses d l b .instanceOf (by simp))
  subclass b := co_iff.mpr (witnesses d l b .subclass (by simp))
  hierarchy := classification d l

end ObjectOnly

theorem object_only (d : Directories) :
    ObjectOnly.Bounds d .single ∧ ObjectOnly.Bounds d .double :=
  ⟨ObjectOnly.complexity ..,ObjectOnly.complexity ..⟩

end ModalDL
