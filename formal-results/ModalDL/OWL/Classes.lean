import ModalDL.OWL.Hierarchy

/-! Collect every named class. DisjointUnion stores its defined name
outside the ordinary expression trees. Retain the last occurrence in
a fixed traversal so that the answer matrix has no duplicate rows. -/
namespace ModalDL.OWL.AllClasses
open DL Time Prog Compiler
variable {s : Sig}

def atom : Concept s → List Nat
  | .atom i => [i]
  | _ => []

def head : Law s → List Nat
  | .disjointUnion i _ => [i]
  | _ => []

def names (o : Document s) :=
  distinct (o.laws.flatMap head ++ (pool o.roots).flatMap atom)

theorem covers (o : Document s) (i : Nat) :
    i ∈ names o ↔ (∃ cs, Law.disjointUnion i cs ∈ o.laws) ∨
      Concept.atom i ∈ pool o.roots := by
  simp only [names,mem_distinct,List.mem_append,List.mem_flatMap]
  constructor
  · rintro (⟨l,h,g⟩|⟨c,h,g⟩)
    · left
      cases l <;> simp [head] at g
      subst i
      exact ⟨_,h⟩
    · right
      cases c <;> simp [atom] at g
      subst i
      exact h
  · rintro (⟨cs,h⟩|h)
    · exact .inl ⟨_,h,by simp [head]⟩
    · exact .inr ⟨_,h,by simp [atom]⟩

theorem nodup (o : Document s) : (names o).Nodup := by
  unfold names
  generalize o.laws.flatMap head ++ (pool o.roots).flatMap atom = xs
  induction xs with
  | nil => simp [distinct]
  | cons i xs ih =>
    rw [distinct]
    split
    · exact ih
    · simp_all

def pick (i : Nat) := tests current.left.left i (array [current.left.right]) (num 0)
def gather (doc : Prog) := op .unique (append (bind doc.right.left (pick 3))
  (bind (Builder.makePool (Builder.roots doc)) (pick 1)))

theorem atom_eval (x : D) (c : Concept s) :
    (pick 1).run (.pair x (Code.concept c)) = .seq D.num (atom c) := by
  cases c <;> rfl

theorem head_eval (x : D) (c : Law s) :
    (pick 3).run (.pair x (Code.law c)) = .seq D.num (head c) := by
  cases c <;> rfl

theorem gather_eval {x : D} {doc : Prog} {o : Document s}
    (e : doc.run x = Code.document o) :
    (gather doc).run x = .seq D.num (names o) := by
  have l : doc.right.left.run x = .seq Code.law o.laws := by rw [run_left,run_right,e]; rfl
  have t := app_eval
    (bind_to (k:=head) (f:=pick 3) l (fun a _ => head_eval _ a))
    (bind_to (k:=atom) (f:=pick 1) (Builder.makePool_eval (Builder.roots_eval o e))
      (fun a _ => atom_eval _ a))
  rw [gather,run_op,t,Op.run,D.list_seq,unique_map _ (fun _ _ => D.num.injEq .. |>.to_iff),
    D.seq_id]
  rfl

def input (f : InputFile) : D := .pair f.schema f.code
def all (f : InputFile) : Vocabulary := ⟨f,names f.document⟩
def augment (l : Level) := both copy (gather (Builder.readDoc l copy.right))

theorem augment_eval {l} {f : InputFile} (g : f.supplied l) :
    (augment l).run (input f) = (all f).code :=
  pair_congr rfl (gather_eval (f.read_correct g rfl))

end ModalDL.OWL.AllClasses
