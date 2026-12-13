import ModalDL.Data.Test
import ModalDL.OWL.Export
import ModalDL.Short.Presentation

namespace ModalDL.DataTest
open DL OWL Time Prog Compiler

def ask (l : Level) (x : D) (p : Certificate.Pattern) (k : Nat) : OWL.Problem :=
  ⟨⟨x,sig,document p k,auxiliary l sig⟩,.consistency⟩

theorem legal (l : Level) (x p k) : (ask l x p k).legal l .consistency :=
  ⟨rfl,allowed p k,auxiliary_ready (fun _ => rfl)⟩

def assertion (op : Comparison) (k r : Prog) :=
  let arg := both (.lit (Code.compare op)) (both k (both (.lit (Enc.prop property)) r))
  both (.lit (Code.assertion (size 0))) (array [leaf 19 arg])

def emitClause :=
  tests current.right 1 (assertion .minimum copy.outer.right.right current.left)
    (assertion .maximum (num 0) current.left)

def emit (l : Level) :=
  let fs := both (assertion .exact copy.right.right (num 0)) (map copy.right.left emitClause)
  let file := both (.lit (Enc.sig sig)) (both (num 0) fs)
  let packed := match l with
    | .single => both file (.lit (Enc.oldBank (Bank.empty (Role sig))))
    | .double => file
  both copy.left (both packed (num 0))

theorem clause_eval (x p k z) :
    emitClause.run (.pair (Certificate.request x p k) (Certificate.signed z)) =
    Code.fact (clause k z) := by
  rcases z with ⟨i,_|_⟩ <;>
    simp only [clause,Code.fact,Fact.roots,D.seq,Code.concept,Objects.range_index] <;> rfl

theorem emit_eval (l x p k) :
    (emit l).run (Certificate.request x p k) = (ask l x p k).code := by
  have fs : (map copy.right.left emitClause).run (Certificate.request x p k) =
      .seq Code.fact (p.map (clause k)) :=
    map_to (a:=Certificate.signed) rfl fun z _ => clause_eval _ _ _ _
  cases l
  · exact pair_congr rfl (pair_congr (pair_congr (pair_congr rfl (pair_congr rfl
      (pair_congr rfl fs))) rfl) rfl)
  · exact pair_congr rfl (pair_congr (pair_congr rfl (pair_congr rfl (pair_congr rfl fs))) rfl)

theorem reduction (d : Directories) (l : Level) :
    (Certificate.capacity (interpretation d)).Reduces (OWL.decision d l .consistency) := by
  refine ⟨emit l,?_⟩
  rintro ⟨x,p,k⟩ _
  exact ⟨ask l x p k,legal ..,emit_eval ..,correct (d x) p k⟩

theorem chainless (d : Directories) :
    (Certificate.capacity (interpretation d)).Reduces
      (Short.decision Short.chainless d false .consistency) := by
  refine ⟨emit .double,?_⟩
  rintro ⟨x,p,k⟩ _
  have h : Short.chainless sig (document p k) :=
    by simp [Short.chainless,Short.Short,Roles.source,document]
  exact ⟨ask .double x p k,⟨legal ..,h,by simp⟩,emit_eval ..,correct (d x) p k⟩

end ModalDL.DataTest
