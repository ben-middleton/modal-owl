import ModalDL.Time.Extract

/-! Metric completeness of classification, including the promise that the
input ontology has a model. All oracle questions are compiled together.
There is no oracle use in the gate construction or the readout. -/
namespace ModalDL.Time
open DL Lower Decision FunctionProblem Prog

namespace FunctionProblem
variable {l : Level} {P : FunctionProblem.{u}} {Q : FunctionProblem.{v}}
  {R : FunctionProblem.{w}}

theorem Metric.trans (a : P.Metric Q) (b : Q.Metric R) : P.Metric R := by
  obtain ⟨f,g,h⟩ := a
  obtain ⟨p,q,k⟩ := b
  refine ⟨after p f,after g (both copy.left (after q (both (after f copy.left) copy.right))),?_⟩
  intro x hx
  obtain ⟨y,hy,e,r⟩ := h x hx
  obtain ⟨z,hz,d,s⟩ := k y hy
  exact ⟨z,hz,by rw [run_after,e,d],by
    simp only [run_after,run_both,run_left,run_copy,D.fst,run_right,D.snd,e,s,r]⟩

theorem ParallelHard.push (g : ParallelHard l P) (e : P.Metric Q) : ParallelHard l Q :=
  fun _ h => (g _ h).trans e

end FunctionProblem

noncomputable def batchAnswers (l : Level) : FunctionProblem :=
  ⟨Batch,Enc.batch,permitted l,Lowering.results⟩

theorem hierarchy_lower (d l) :
    (batchAnswers l).Metric (hierarchy d l) ∧
    (batchAnswers l).Metric (consistentHierarchy d l) := by
  constructor
  · refine ⟨Lowering.makeHierarchy l,Lowering.extract,?_⟩
    intro b h
    exact ⟨Lowering.classify b l,(Lowering.permitted_class b l d h).1,Lowering.make_eval b l,
      Lowering.extract_eval b l d h⟩
  · refine ⟨Lowering.makeHierarchy l,Lowering.extract,?_⟩
    intro b h
    exact ⟨Lowering.classify b l,Lowering.permitted_class b l d h,Lowering.make_eval b l,
      Lowering.extract_eval b l d h⟩

theorem indexed {qs : List D} {f : D → D} {g : Fin qs.length → D}
    (h : ∀ i, f (qs.get i) = g i) :
    D.seq f qs = D.seq g (List.finRange qs.length) := by
  have e := D.seq_map f qs.get (List.finRange qs.length)
  rw [Compiler.enumerate] at e
  rw [e, show (fun i => f (qs.get i)) = g from funext h]

theorem batch_metric {l L f pre post} (g : (language L).Reduces (hardInputs l))
    (works : (FunctionProblem.total f).computes pre post L) :
    (FunctionProblem.total f).Metric (batchAnswers l) := by
  obtain ⟨p,h⟩ := g
  refine ⟨after (map copy (after p current)) pre,post,?_⟩
  intro x _
  let qs := (pre.run x).list
  have chosen (i : Fin qs.length) : ∃ t : Seed, (hardInputs l).legal t ∧
      p.run (qs.get i) = Enc.seed t ∧ (L (qs.get i) ↔ t.positive) := h (qs.get i) trivial
  let b : Batch := ⟨qs.length,fun i => (chosen i).choose⟩
  have ok (i : Fin b.count) : (hardInputs l).legal (b.item i) ∧
      p.run (qs.get i) = Enc.seed (b.item i) ∧ (L (qs.get i) ↔ (b.item i).positive) :=
    (chosen i).choose_spec
  refine ⟨b,⟨fun i => (ok i).1.1,fun e i => (ok i).1.2 e⟩,?_,?_⟩
  · change D.seq p.run qs = Enc.batch b
    exact indexed (qs:=qs) (g:=fun i => Enc.seed (b.item i)) (fun i => (ok i).2.1)
  · have r : replies L (pre.run x) = Lowering.results b :=
      indexed (qs:=qs) (f:=fun y => bit (L y)) (g:=fun i => bit (b.item i).positive)
        (fun i => congrArg bit (propext (ok i).2.2))
    change post.run (.pair x (Lowering.results b)) = f x
    rw [← r]
    exact works x trivial

theorem batch_hard {l} (g : Hard l (hardInputs l)) : ParallelHard l (batchAnswers l) := by
  rintro f ⟨L,pre,post,member,works⟩
  exact batch_metric (g L member) works

structure HierarchyBounds (d : Datatypes) (l : Level) : Prop where
  full : ParallelComplete l (hierarchy d l)
  promised : ParallelComplete l (consistentHierarchy d l)

theorem classification {d l} (h : OrdinaryBounds d l) : HierarchyBounds d l :=
  ⟨⟨(hierarchy_upper h.upper).1,(batch_hard h.lower).push (hierarchy_lower d l).1⟩,
   ⟨(hierarchy_upper h.upper).2,(batch_hard h.lower).push (hierarchy_lower d l).2⟩⟩

/-- The decision and function results have exactly the same ordinary premises. -/
theorem complexity {d l} (h : OrdinaryBounds d l) : DecisionBounds d l ∧ HierarchyBounds d l :=
  ⟨decisions h,classification h⟩

end ModalDL.Time
