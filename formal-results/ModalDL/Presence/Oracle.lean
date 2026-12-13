import ModalDL.Presence.Encoding
import ModalDL.OWL.Oracle

/-! The extra tests of local existence contain no modal operators.
Bound the labels and the sizes of the ordinary queries by the length
of the original document and question, before inserting guards. -/
namespace ModalDL.Presence
open Time Time.Prog DL OWL
variable {s : Sig}

namespace Labels
open OWL.Size

def count (c : Concept s) := total modal c.parts

theorem guarded (c : Concept s) : count (guard c) = count c := by
  have aux : count (body c) = count c := by
    induction c <;> simp only [count,body,Concept.parts,E,whenHere,total_cons,total_nil,
      total_append,modal,Nat.zero_add,Nat.add_zero] at * <;> simp_all
  simpa only [count,guard,Concept.parts,E,total_cons,total_nil,total_append,modal,
    Nat.zero_add,Nat.add_zero] using aux

theorem laws (l : Law s) : total count (lower l).roots = total count l.roots := by
  have list (cs : List (Concept s)) : total count (cs.map guard) = total count cs := by
    simp [total_map,guarded]
  cases l <;> simp only [lower,Law.roots,Key.map,total_cons,total_nil,list,guarded] <;>
    simp [count,Concept.parts,modal,E,whenHere,show ∀ c : Concept s,
      total modal (guard c).parts = total modal c.parts from guarded]

theorem facts (a : Fact s) : total count (actual a).roots = total count a.roots := by
  cases a <;> simp [actual,Fact.roots,guarded]

theorem operands (q : Ask s) :
    total count (question q).operands = total count q.operands := by
  cases q <;> simp [question,Ask.operands,guarded]

theorem unchanged (o : Document s) (q : Ask s) :
    total modal ((question q).tab (compile o)) = total modal (q.tab o) := by
  have init (as : List (Person s)) :
      total count ((as.map (fun a => Fact.member a E)).flatMap Fact.roots) = 0 := by
    induction as <;> simp [Fact.roots,count,E,Concept.parts,modal] at *
    assumption
  simp only [Ask.tab,OWL.pool,total_flatMap]
  change total count ((question q).roots (compile o)) = total count (q.roots o)
  simp only [Ask.roots,Document.roots,compile,List.flatMap_cons,List.flatMap_append,total_append,
    operands,init,Nat.zero_add]
  have nonempty : total count (Law.sub .top (.some .top (E (s:=s)))).roots = 0 := rfl
  simp only [total_flatMap,total_map,laws,facts,nonempty,Nat.zero_add]

theorem slots (o : Document s) (q : Ask s) :
    s.names+(table (taskFor (compile o) (question q))).length ≤ (raw o q).mass := by
  apply Nat.le_trans _ (input o q)
  apply Nat.add_le_add_left
  apply Nat.le_trans (distinct_length _)
  rw [exact_roots,Ask.ontology,normalized_count,unchanged]
  exact Nat.mul_le_mul_left 2 (modal_total _)

end Labels

namespace Program

def pair (k : Kind) := both (after document copy.left) (ask copy.right k)

theorem pair_eval (o : Document s) (q : Ask s) :
    (pair q.kind).run (Size.raw o q) = Size.raw (compile o) (question q) :=
  Compiler.pair_congr (document_eval _) (ask_eval q rfl)

def limit (k : Kind) (n : Nat) := Size.limit k ((pair k).bound n)

theorem polynomial (k : Kind) : Polynomial (limit k) :=
  (Size.polynomial k).comp (pair k).poly

def joint (k : Kind) :=
  after Outer.Program.plain (after (Size.normalize k) (pair k))

theorem joint_eval (o : Document s) (q : Ask s) :
    (joint q.kind).run (Size.raw o q) =
      Enc.theory (Outer.reduce (Size.taskFor (compile o) (question q))) := by
  have kind : (question q).kind = q.kind := by cases q <;> rfl
  rw [joint,run_after,run_after,pair_eval]
  have e := Size.normalize_eval (compile o) (question q)
  rw [kind] at e
  rw [e,Outer.Program.plain_eval]

theorem joint_polynomial (k : Kind) : Polynomial (joint k).bound := (joint k).poly

end Program

/-- Separate-world rejection filter followed by one exact joint query.
The latter has polynomial encoding size, even when many templates are
required. -/
theorem oracle (o : Document s) (q : Ask s) (d : Directory)
    (check : Task s (Plain s (table (Size.taskFor (compile o) (question q))).length) → Bool)
    (ok : ∀ g w, check (Query.localTest (DL.compile (Size.taskFor (compile o) (question q))) g w)=true ↔
      Ordinary (Query.localTest (DL.compile (Size.taskFor (compile o) (question q))) g w) d.map) :
    let t := Size.taskFor (compile o) (question q)
    let n := s.names
    let j := (table t).length
    let l := (Size.raw o q).mass
    let result := Elimination.run (Query.oracle (DL.compile t) check)
    (result.any Prod.fst=true ∧ Target.Consistent d.map (Outer.reduce t) ↔
      q.kind.witness (answer o d q)) ∧
    (Enc.theory (Outer.reduce t)).mass ≤ (Program.joint q.kind).bound l ∧
    (result.map Prod.snd).sum ≤ 2^(n*n+j*n)*((2^j+1)*(2+n*j+2^j*j)) ∧
    n+j ≤ l ∧ ∀ g w, (Query.localTest (DL.compile t) g w).size ≤ Program.limit q.kind l*(1+2^j) := by
  obtain ⟨ans,calls,_,size⟩ := Size.oracle (compile o) (question q) d check ok
  have kind : (question q).kind=q.kind := by cases q <;> rfl
  rw [←Size.iff_answer] at ans
  have joint := ((Program.joint q.kind).bounded (Size.raw o q)).1
  rw [Program.joint_eval] at joint
  rw [kind] at size
  have bound := ((Program.pair q.kind).bounded (Size.raw o q)).1
  rw [Program.pair_eval] at bound
  refine ⟨?_,joint,calls,Labels.slots o q,fun g w =>
    Nat.le_trans (size g w) (Nat.mul_le_mul_right _ ((Size.polynomial _).mono bound))⟩
  rw [ans,←Outer.reduce_correct]
  have z := Outer.iff_answer (compile o) (question q) d
  rw [kind,compile_correct] at z
  refine Iff.trans (and_iff_right_of_imp ?_) z
  exact fun ⟨f,_,ok⟩ => ⟨f,ok⟩

end ModalDL.Presence
