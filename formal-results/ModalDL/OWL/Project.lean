import ModalDL.OWL.Declare

/-! Extract the requested submatrix from the full ontology matrix. -/
namespace ModalDL.OWL.AllClasses
open DL Time Prog Compiler

variable (h : Vocabulary) (d : Directories)

theorem entails (i j) : (all (declare h)).entails d i j ↔ h.entails d i j :=
  forall_congr' fun f => imp_congr (same h (d h.schema) f) Iff.rfl

def get (x y names answer : Prog) :=
  let i := bin .index x names
  let j := bin .index y names
  bin .get (bin .add (bin .mul i (op .length names)) j) answer

theorem index_eval {p q : Prog} {x i ns}
    (e : p.run x = D.num i) (g : q.run x = .seq D.num ns) :
    (bin .index p q).run x = .num (ns.idxOf i) := by
  rw [run_bin,e,g,Op.run,D.snd,D.fst,D.list_seq,idx_map _ (fun _ _ => D.num.injEq .. |>.to_iff)]

theorem located {i ns} (g : i ∈ (ns : List Nat)) :
    ns[ns.idxOf i]? = some i := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length g)]
  exact congrArg some (at_idx g)

theorem get_eval {p q a b : Prog} {x i j}
    (e : p.run x = .num i) (f : q.run x = .num j)
    (n : a.run x = .seq D.num (all (declare h)).names)
    (z : b.run x = (all (declare h)).matrix d) (hi : i ∈ h.names) (hj : j ∈ h.names) :
    (get p q a b).run x = bit (h.entails d i j) := by
  have t := cross_lookup (located (mentions h hi)) (located (mentions h hj))
  rw [get,run_bin,run_bin,run_bin,index_eval e n,index_eval f n,run_op,n,z]
  simp only [Op.run,D.fst,D.snd,D.number,D.list_seq,List.length_map,
    Vocabulary.matrix,List.getElem?_map,Vocabulary.asks,t]
  exact congrArg bit (propext (entails h d i j))

def project (l : Level) :=
  let ns := copy.left.right
  let c := after (augment l) (after (expand l) copy.left)
  bind ns (map ns.outer (get current.outer current c.right.outer.outer copy.right.outer.outer))

theorem project_eval {l} (g : h.legal l) :
    (project l).run (.pair h.code ((all (declare h)).matrix d)) = h.matrix d := by
  unfold project Vocabulary.matrix Vocabulary.asks
  refine bind_to (a:=D.num) rfl ?_
  intro i hi
  refine map_to (a:=D.num) rfl ?_
  intro j hj
  refine get_eval h d rfl rfl ?_ rfl hi hj
  rw [run_outer,run_outer,run_right,run_after,run_after,run_left,run_copy,D.fst,
    expand_eval h g,augment_eval (f:=declare h) (allowed h g).2]
  rfl

end ModalDL.OWL.AllClasses
