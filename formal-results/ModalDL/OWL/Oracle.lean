import ModalDL.OWL.Slots

namespace ModalDL.OWL.Size
open Time Prog Compiler DL
variable {s : Sig}

def raw (o : Document s) (q : Ask s) :=
  D.pair (Code.document o) (Code.question q)

def normalize (k : Kind) :=
  let rows := Builder.makePool (append (Builder.roots copy.left) (Builder.extra copy.right k))
  save rows (ask (after Builder.normalize (both copy.left.outer current))
    (Builder.query current copy.right.outer k) k)

theorem normalize_eval (o : Document s) (q : Ask s) :
    (normalize q.kind).run (raw o q)=Enc.input (taskFor o q) := by
  have e : (Builder.makePool (append (Builder.roots copy.left)
      (Builder.extra copy.right q.kind))).run (raw o q)=.seq Code.concept (q.tab o) :=
    Builder.makePool_eval (app_eval (Builder.roots_eval _ rfl) (Builder.extra_eval _ rfl))
  rw [normalize,run_save,e]
  unfold taskFor
  have h := ask_eval (q.ontology o) (q.question o)
    (x:=.pair (raw o q) (.seq Code.concept (q.tab o)))
    (b:=after Builder.normalize (both copy.left.outer current))
    (e:=Builder.query current copy.right.outer q.kind) (Builder.normalize_eval o _)
    (Builder.query_eval q _ rfl rfl)
  rw [show (q.question o).kind=q.kind from q.translate_kind _] at h
  exact h

theorem bounded (o : Document s) (q : Ask s) :
    (taskFor o q).size ≤ (normalize q.kind).bound (raw o q).mass := by
  have h := ((normalize q.kind).bounded (raw o q)).1
  rw [normalize_eval] at h
  exact Nat.le_trans (task _) h

def limit (k : Kind) (n : Nat) :=
  let b := (normalize k).bound n
  Query.poly (2*b+b*(2*b))

theorem polynomial (k : Kind) : Polynomial (limit k) := by
  have p := (normalize k).poly
  have q := (Polynomial.const 2).mul p
  have g := q.add (p.mul q)
  exact .add (.add (.const _) (.mul (.const _) g))
    (.mul (.add (.add (.add (.const _) g) g) (.mul g g)) (.add (.const _) (.mul (.const _) g)))

theorem iff_answer (o : Document s) (q : Ask s) (d : Directory) :
    Holds (taskFor o q) d.map ↔ q.kind.witness (q.answer o d) := by
  rw [taskFor,← Question.witness,q.correct,Ask.question,Ask.translate_kind]

theorem oracle (o : Document s) (q : Ask s) (d : Directory)
    (check : Task s (Plain s (table (taskFor o q)).length) → Bool)
    (ok : ∀ g w, check (Query.localTest (compile (taskFor o q)) g w)=true ↔
      Ordinary (Query.localTest (compile (taskFor o q)) g w) d.map) :
    let t := taskFor o q
    let n := s.names
    let j := (table t).length
    let l := (raw o q).mass
    let result := Elimination.run (Query.oracle (compile t) check)
    (result.any Prod.fst=true ↔ q.kind.witness (q.answer o d)) ∧
    (result.map Prod.snd).sum ≤ 2^(n*n+j*n)*((2^j+1)*(2+n*j+2^j*j)) ∧
    n+j ≤ l ∧ ∀ g w, (Query.localTest (compile t) g w).size ≤ limit q.kind l*(1+2^j) := by
  obtain ⟨ans,calls,_,_,size⟩ := Query.reduction (taskFor o q) d.map check ok
  refine ⟨ans.trans (iff_answer ..),calls,slots o q,fun g w => Nat.le_trans (size g w) ?_⟩
  have b := bounded o q
  have h := Nat.mul_le_mul_left 2 b
  exact Nat.mul_le_mul_right _ (Query.poly_mono (Nat.add_le_add h (Nat.mul_le_mul b h)))

end ModalDL.OWL.Size
