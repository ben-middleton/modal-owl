import ModalDL.Time.Problems

namespace ModalDL.Time
open DL Roles
namespace Compiler
open Prog

def alter (base localReq globalReq : Prog) :=
  let a := base.right
  both base.left (assemble (rs a) (ds a) (subs a) (keys a) localReq globalReq)

def addHere (base c : Prog) :=
  alter base (both c (here base.right)) (there base.right)

def ask (base extra : Prog) : Kind → Prog
  | .consistency => base
  | .satisfiability => addHere base extra
  | .instanceOf => addHere base (Build.andC (leaf 3 (tag 0 extra.left)) (Build.neg extra.right))
  | .subclass => alter base (here base.right)
      (array [Build.andC extra.left (Build.neg extra.right)])

theorem ask_eval {s : Sig} (o : Ontology s) (q : Question s) {x b e}
    (hb : Prog.run b x = Enc.input o.input) (he : Prog.run e x = q.code) :
    (ask b e q.kind).run x = Enc.input (q.test o) := by
  cases q <;>
    simp only [Question.kind,ask,addHere,alter,assemble,rs,ds,subs,keys,here,there,Build.andC,
      Build.neg,run_array_cons,run_array_nil,run_node,run_tag,run_num,run_both,run_unary,
      run_leaf,run_left,run_right,hb,he] <;> rfl

def decide (l : Level) (k : Kind) :=
  let inputs := copy.right.left
  let payload := copy.right.right
  both copy.left (match l with
    | .double => after reduction (ask inputs payload k)
    | .single => after prepared (both (ask inputs.left payload k) inputs.right))

theorem decide_eval (r : Request) (d : Datatypes) {l k} (h : r.legal l k) :
    (decide l k).run r.code = (ordinary d l).code r.translate := by
  have g := h.2.2
  rw [← h.1]
  unfold Request.code
  cases e : r.bank <;> rw [e] at g <;> cases l
  · contradiction
  · rw [decide,run_both,run_after,ask_eval r.ontology r.question rfl rfl,reduction_eval]
    unfold Request.translate
    rw [e]; rfl
  · rw [decide,run_both,run_after,run_both,ask_eval r.ontology r.question rfl rfl]
    rename_i b
    have z := prepared_eval r.test b
    unfold Request.translate
    rw [e]
    exact pair_congr rfl z
  · contradiction

end Compiler

theorem upper (d : Datatypes) (l : Level) (k : Kind) :
    (witnessProblem d l k).Reduces (ordinary d l) :=
  ⟨Compiler.decide l k,fun r hr =>
    ⟨r.translate,r.profile hr d,Compiler.decide_eval r d hr,r.correct d hr⟩⟩

theorem Decision.strengthen {A : Decision} (g : A.Input → Prop) :
    (A.restrict g).Reduces A :=
  ⟨.copy,fun x h => ⟨x,h.1,rfl,Iff.rfl⟩⟩

theorem upper_consistent (d : Datatypes) (l : Level) (k : Kind) :
    (consistentWitness d l k).Reduces (ordinary d l) :=
  (Decision.strengthen _).trans (upper d l k)

end ModalDL.Time
