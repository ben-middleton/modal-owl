import ModalDL.Time.Upper

namespace ModalDL.Time
open DL Roles Lower

theorem add_actual {s} {o : Ontology s} (h : Profile o.input)
    {c} (k : ∀ S, safe S c) : Profile (o.actual c) := by
  obtain ⟨S,g⟩ := h
  refine ⟨S,g.toBase,?_⟩
  intro a ha
  have eq : (o.actual c).roots = c :: o.input.roots := rfl
  rw [eq] at ha
  rcases List.mem_cons.mp ha with rfl|e
  · exact k _
  · exact g.roots _ e

theorem add_goal {s} {o : Ontology s} (h : Profile o.input)
    {c e} (k : ∀ S, safe S c) (j : ∀ S, safe S e) : Profile (o.outside c e) := by
  obtain ⟨S,g⟩ := h
  refine ⟨S,g.toBase,?_⟩
  intro a ha
  simp only [Ontology.outside,Task.roots,List.mem_append,List.mem_singleton] at ha
  rcases ha with (((q|rfl)|q)|q)
  · exact g.roots a (o.input.here_mem q)
  · exact ⟨k _,j _⟩
  · exact g.roots a (List.mem_append_left _ (List.mem_append_right _ (List.mem_append.mpr q)))
  · exact g.roots a (List.mem_append_right _ q)

def auxiliary (l : Level) (s : Sig) : Option (Bank (Role s)) :=
  match l with
  | .single => some (Bank.empty _)
  | .double => none

theorem auxiliary_ready {s} {l} {rs : List (RoleLaw s)}
    (g : l = .single → rs = []) : ready l (source rs) (auxiliary l s) := by
  cases l with
  | single => rw [g rfl]; exact Bank.empty_correct
  | double => trivial

def permitted (l : Level) (b : Batch) := b.valid ∧ (l = .single → ∀ i, (b.item i).roles = [])

namespace Lowering
variable (b : Batch) (l : Level) (d : Datatypes) (i : Fin b.count)

def q : Kind → Question b.sig
  | .consistency => .consistency
  | .satisfiability => .satisfiability (b.G i)
  | .instanceOf => .instanceOf b.ask (b.H i)
  | .subclass => .subclass (b.G i) (b.H i)

def premises : Kind → Ontology b.sig
  | .consistency => b.force i
  | _ => b.ontology

def request (k : Kind) : Request :=
  ⟨.num 0,b.sig,premises b i k,q b i k,auxiliary l b.sig⟩

theorem request_legal (h : permitted l b) (k : Kind) : (request b l i k).legal l k := by
  have r := auxiliary_ready (rs:=b.ontology.input.roles) (l:=l)
    (fun a => b.no_chains (h.2 a))
  have p := b.profile h.1
  cases k with
  | consistency =>
    exact ⟨rfl,add_actual (c:=.conj (.nom (.inl b.ask)) (b.G i)) p (fun _ => ⟨trivial,trivial⟩),r⟩
  | satisfiability => exact ⟨rfl,add_actual (c:=b.G i) p (fun _ => trivial),r⟩
  | instanceOf =>
    exact ⟨rfl,add_actual (c:=.conj (.nom (.inl b.ask)) (.neg (b.H i))) p
      (fun _ => ⟨trivial,trivial⟩),r⟩
  | subclass =>
    exact ⟨rfl,add_goal (c:=b.G i) (e:=b.H i) p (fun _ => trivial) (fun _ => trivial),r⟩

theorem request_correct (h : permitted l b) (k : Kind) :
    (b.item i).positive ↔ (witnessProblem d l k).yes (request b l i k) := by
  cases k with
  | consistency => exact (b.query_consistent _ h.1 i).symm
  | satisfiability => exact (b.query_sat _ h.1 i).symm
  | instanceOf => exact (b.query_instance _ h.1 i).symm
  | subclass => exact (b.query_sub _ h.1 i).symm

def oneInput (t : Seed) : Batch := ⟨1,fun _ => t⟩

theorem one_legal {t} (h : (hardInputs l).legal t) : permitted l (oneInput t) :=
  ⟨fun _ => h.1,fun a _ => h.2 a⟩

theorem one_code (t : Seed) : Enc.batch (oneInput t) = .pair (Enc.seed t) (.num 0) := rfl

open Prog

def augment (l : Level) (base : Prog) :=
  match l with
  | .double => base
  | .single => both base (Compiler.emptyBank base.left.right.right.left)

theorem augment_eval {s} (t : Input s) {p x} (h : Prog.run p x = Enc.input t) :
    (augment l p).run x = packCode Enc.oldBank (auxiliary l s) (Enc.input t) := by
  cases l with
  | double => exact h
  | single =>
    rw [augment,run_both,h,Compiler.emptyBank_eval s (by simp [h,Enc.input,Enc.sig])]
    rfl

def freshName := op .length room
def exprG (j : Prog) := leaf 1 (index j count (num 0))
def exprH (j : Prog) := leaf 1 (index j count (num 1))

def statement (j : Prog) : Kind → Prog
  | .consistency => num 0
  | .satisfiability => exprG j
  | .instanceOf => both freshName (exprH j)
  | .subclass => both (exprG j) (exprH j)

def given (j : Prog) : Kind → Prog
  | .consistency => Compiler.addHere combine
      (Build.andC (leaf 3 (tag 0 freshName)) (exprG j))
  | _ => combine

def buildRequest (l : Level) (j : Prog) (k : Kind) :=
  both (num 0) (both (augment l (given j k)) (statement j k))

theorem fresh_eval : freshName.run (Enc.batch b) = Enc.fin b.ask := by
  rw [freshName,run_op,Op.run,room_eval]
  rfl

theorem class_eval {j} (h : Prog.run j (Enc.batch b) = Enc.fin i) :
    (exprG j).run (Enc.batch b) = Enc.expr (b.G i) ∧
    (exprH j).run (Enc.batch b) = Enc.expr (b.H i) := by
  constructor
  · rw [exprG,run_leaf,index_eval b i (k:=0) h (count_eval b) rfl]; rfl
  · rw [exprH,run_leaf,index_eval b i (k:=1) h (count_eval b) rfl]; rfl

theorem given_eval (k) {j} (h : Prog.run j (Enc.batch b) = Enc.fin i) :
    (given j k).run (Enc.batch b) = Enc.input (premises b i k).input := by
  cases k with
  | consistency =>
    have g := (class_eval b i h).1
    simp only [given,Compiler.addHere,Compiler.alter,Compiler.assemble,Compiler.here,
      Compiler.there,Compiler.subs,Compiler.keys,Compiler.rs,Compiler.ds,run_both,run_right,
      run_left,combine_eval,Build.andC,run_node,run_tag,run_leaf,g,fresh_eval]
    rfl
  | _ => exact combine_eval _

theorem build_eval (k) {j} (h : Prog.run j (Enc.batch b) = Enc.fin i) :
    (buildRequest l j k).run (Enc.batch b) = (request b l i k).code := by
  rw [buildRequest,run_both,run_both,augment_eval l _ (given_eval b i k h)]
  refine Compiler.pair_congr rfl (Compiler.pair_congr rfl ?_)
  change (statement j k).run _ = (q b i k).code
  obtain ⟨a,g⟩ := class_eval b i h
  cases k <;> simp only [statement,q,run_both,Question.code,a,g,fresh_eval,run_num]

def single (l : Level) (k : Kind) := after (buildRequest l (num 0) k) (array [copy])

theorem single_eval (t : Seed) (k) :
    (single l k).run (Enc.seed t) = (request (oneInput t) l (0 : Fin 1) k).code :=
  build_eval (oneInput t) l (0 : Fin 1) k (j:=num 0) rfl

end Lowering

open Lowering

theorem lower (d : Datatypes) (l : Level) (k : Kind) :
    (hardInputs l).Reduces (witnessProblem d l k) :=
  ⟨single l k,fun t ht =>
    ⟨_,request_legal (oneInput t) l (0 : Fin 1) (one_legal l ht) k,single_eval l t k,request_correct (oneInput t) l d (0 : Fin 1) (one_legal l ht) k⟩⟩

theorem lower_consistent (d : Datatypes) (l : Level) (k : Kind) (g : k ≠ .consistency) :
    (hardInputs l).Reduces (consistentWitness d l k) := by
  refine ⟨single l k,?_⟩
  intro t ht
  have h := one_legal l ht
  refine ⟨_,⟨request_legal (oneInput t) l (0 : Fin 1) h k,?_⟩,single_eval l t k,request_correct (oneInput t) l d (0 : Fin 1) h k⟩
  cases k with
  | consistency => contradiction
  | _ => exact (oneInput t).consistent _ h.1

end ModalDL.Time
