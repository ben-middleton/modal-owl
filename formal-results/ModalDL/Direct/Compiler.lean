import ModalDL.Direct.Program

namespace ModalDL.Direct.Program
open DL Time Prog Time.Compiler
variable {s : Sig}

def entries := copy.left.right.right.left
def index := op .length entries
def signature := both copy.left.left (both copy.left.right.left
  (both (append entries (array [index])) copy.left.right.right.right))

theorem index_eval (t : Input s) : index.run (Enc.input t)=.num s.roles := by
  change Op.length.run (Enc.directory s.roles)=_
  simp [Op.run,Enc.directory]

theorem signature_eval (t : Input s) : signature.run (Enc.input t)=Enc.sig (more s) := by
  refine pair_congr rfl (pair_congr rfl (pair_congr ?_ rfl))
  change (append entries (array [index])).run (Enc.input t)=Enc.directory (s.roles+1)
  rw [Enc.directory_eq,D.indices,List.range_succ]
  exact app_eval (Enc.directory_eq s.roles) (by rw [run_array_cons,index_eval]; rfl)

def r := tag 0 index
def inverse := tag 1 index
def inclusion (l q : Prog) := tag 0 (both l q)
def axioms := array [inclusion (num 0) r,inclusion (array [r]) inverse,inclusion (array [r,r]) r]

theorem r_eval (t : Input s) : r.run (Enc.input t)=Enc.role (fresh s) := by
  rw [r,run_tag,index_eval]; rfl

theorem axioms_eval (t : Input s) :
    axioms.run (Enc.input t) = .seq Enc.roleLaw (equivalence s) := by
  simp only [axioms,inclusion,run_array_cons,run_array_nil,run_tag,run_both,
    r_eval,inverse,index_eval]
  rfl

theorem old_laws (rs : List (RoleLaw s)) :
    D.seq Enc.roleLaw rs=D.seq Enc.roleLaw (rs.map oldLaw) := by
  rw [D.seq_map]
  suffices Enc.roleLaw (s:=s)=(fun a => Enc.roleLaw (oldLaw a)) by rw [← this]
  funext a
  cases a <;> simp [oldLaw,Enc.roleLaw,role,D.seq_map]

theorem data_laws (ds : List (DataLaw s)) :
    D.seq Enc.dataLaw ds=D.seq Enc.dataLaw (ds.map data) := by
  rw [D.seq_map]
  suffices Enc.dataLaw (s:=s)=(fun a => Enc.dataLaw (data a)) by rw [← this]
  funext a
  have h (p : P s) : Enc.prop (s:=more s) p = Enc.prop (s:=s) p := by cases p <;> rfl
  cases a <;> simp only [data,Enc.dataLaw,h]

def emit :=
  let use := term r.outer
  let v := copy.right
  both signature (assemble (append axioms (rs v)) (ds v)
    (map (subs v) (both (use current.left) (use current.right)))
    (num 0) (map (here v) (use current)) (map (there v) (use current)))

def out (t : Input s) := D.pair (Enc.sig (more s)) (Enc.task Enc.plain (reduce t))

theorem emit_eval (t : Input s) : emit.run (Enc.input t)=out t := by
  unfold emit assemble out Enc.task
  refine pair_congr (signature_eval _) (pair_congr
    (app_eval (axioms_eval t) (old_laws t.roles)) (pair_congr (data_laws t.datas)
      (pair_congr ?_ (pair_congr rfl (pair_congr ?_ ?_)))))
  · apply map_to (a:=Enc.pairOf Enc.expr) (l:=t.sub)
      (k:=fun p => (translate p.1,translate p.2)) rfl
    intro p _
    exact pair_congr (term_eval (r_eval t) rfl) (term_eval (r_eval t) rfl)
  · exact map_to (a:=Enc.expr) (l:=t.here) rfl (fun _ _ => term_eval (r_eval t) rfl)
  · exact map_to (a:=Enc.expr) (l:=t.there) rfl (fun _ _ => term_eval (r_eval t) rfl)

theorem correct (t : Input s) (d : DataMap) (h : Fragment t) (g : Roles.Profile t) :
    emit.run (Enc.input t)=out t ∧
    (Holds t d ↔ Ordinary (reduce t) d) ∧ Roles.Profile (reduce t) ∧
    (out t).mass ≤ emit.bound (Enc.input t).mass ∧
    emit.time (Enc.input t) ≤ emit.bound (Enc.input t).mass ∧ Polynomial emit.bound := by
  have l := emit.bounded (Enc.input t)
  rw [emit_eval] at l
  exact ⟨emit_eval _,direct h d,profile g,l.1,l.2,emit.poly⟩

end ModalDL.Direct.Program
