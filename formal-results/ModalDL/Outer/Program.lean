import ModalDL.Outer.Translation
import ModalDL.Time.Upper

/-! The extra rules are polynomial in the number of address bits and
modal labels. They do not change the role grammar or its automata. -/
namespace ModalDL.Outer
open DL Time Roles
variable {s : Sig} {m : Nat}

open Target in
theorem grammar (t : Flat s m) : target (Outer.pack t) = target (Target.pack t) := by
  funext a w
  apply propext
  simp only [Outer.pack,target_append,balance,stepRules,carry,target_loop,target_cons,
    target_nil,fromAx,and_false,or_false,false_or,exists_false]

open Target in
theorem profile {t : Input s} (h : Profile t) : OrdinaryProfile (Outer.reduce t) := by
  obtain ⟨S,v⟩ := h
  have a := (compile_valid v).pack_valid
  refine ⟨allow S,?_,?_,a.top,a.bot,?_,List.mem_append_left _ a.symmetry⟩
  · rw [Outer.reduce,grammar]; exact a.regular
  · rw [Outer.reduce,grammar]; exact a.simple
  · rw [Outer.reduce,Outer.pack,List.forall_mem_append]
    refine ⟨a.uses,?_⟩
    simp only [balance,stepRules,carry,List.forall_mem_flatMap,List.forall_mem_append,
      List.forall_mem_cons]
    simp [checked,clean,allow,norm,forward,Node.inv,Target.flag,Target.digit,Target.tag]

def translate (r : Request) : OrdinaryInput :=
  {r.translate with theory := Outer.reduce r.test}

theorem legal {r : Request} {l k} (h : r.legal l k) (d : Datatypes) :
    (ordinary d l).legal (translate r) := by
  refine ⟨profile h.2.1,?_⟩
  change ready l (target (Outer.pack (compile r.test))) _
  rw [grammar]
  exact (r.profile h d).2

namespace Program
open Time.Prog Time.Compiler Time.Build

def extra :=
  let r := step current
  let e := digit current
  let laws := array [func (rev r),sub (neg e) (someC (fwd r) e),
    sub e (someC (rev r) (neg e))]
  bind columns (append (append laws (bind names.outer (carry (fwd r.outer) (named current))))
    (bind slots.outer (carry (fwd r.outer) (bit current))))

theorem extra_eval (t : Flat s m) :
    extra.run (Enc.flat t) = D.seq Enc.ax (balance s m) := by
  unfold extra balance
  refine bind_to (columns_eval t) ?_
  intro i _
  unfold stepRules
  refine app_eval (app_eval rfl (bind_to (a:=Enc.fin) ?_ ?_)) (bind_to (a:=Enc.fin) ?_ ?_)
  · rw [run_outer,names_eval]
  · exact fun _ _ => carry_eval rfl rfl
  · rw [run_outer,slots_eval]
  · exact fun _ _ => carry_eval rfl rfl

def emit := both copy.left (both slots (append (after Compiler.pack copy).right.right extra))

theorem emit_eval (t : Flat s m) : emit.run (Enc.flat t) = Enc.theory (Outer.pack t) := by
  unfold emit Enc.theory Outer.pack
  refine pair_congr rfl (pair_congr (slots_eval t) (app_eval ?_ (extra_eval t)))
  rw [run_right,run_right,run_after,run_copy,pack_eval]
  rfl

def plain := after emit compilation
def supplied := after (both (after emit copy.left) bankProg)
  (both (after compilation copy.left) copy.right)

theorem plain_eval (t : Input s) :
    plain.run (Enc.input t) = Enc.theory (Outer.reduce t) := by
  rw [plain,run_after,compile_eval,emit_eval]
  rfl

theorem supplied_eval (t : Input s) (b : Bank (Role s)) :
    supplied.run (.pair (Enc.input t) (Enc.oldBank b)) =
      .pair (Enc.theory (Outer.reduce t)) (Enc.newBank (b.lift (m:=(table t).length))) := by
  simp only [supplied,run_after,run_left,run_right,run_copy,run_both,D.fst,D.snd,compile_eval,
    bank_eval,emit_eval]
  rfl

def decide (l : Level) (k : Kind) :=
  let inputs := copy.right.left
  let payload := copy.right.right
  both copy.left (match l with
    | .double => after plain (ask inputs payload k)
    | .single => after supplied (both (ask inputs.left payload k) inputs.right))

theorem decide_eval (r : Request) (d : Datatypes) {l k} (h : r.legal l k) :
    (decide l k).run r.code = (ordinary d l).code (translate r) := by
  have g := h.2.2
  rw [← h.1]
  unfold Request.code
  cases e : r.bank <;> rw [e] at g <;> cases l
  · contradiction
  · rw [decide,run_both,run_after,ask_eval r.ontology r.question rfl rfl,plain_eval]
    unfold translate Request.translate
    rw [e]; rfl
  · rw [decide,run_both,run_after,run_both,ask_eval r.ontology r.question rfl rfl]
    rename_i b
    have z := supplied_eval r.test b
    unfold translate Request.translate
    rw [e]
    exact pair_congr rfl z
  · contradiction

end Program
end ModalDL.Outer
