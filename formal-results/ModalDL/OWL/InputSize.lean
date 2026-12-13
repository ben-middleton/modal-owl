import ModalDL.OWL.Upper
import ModalDL.QuerySize

namespace ModalDL.OWL.Size
open Time DL
variable {s : Sig} {A : Type}

theorem charge (w : A → Nat) (f : A → D) (xs : List A)
    (h : ∀ i, w i ≤ (f i).mass) : total w xs ≤ (D.seq f xs).mass := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,D.seq,D.mass]; have := h x; omega

theorem names (n : Nat) : n ≤ (Enc.directory n).mass :=
  by simpa [Enc.directory] using D.seq_length Enc.fin (List.finRange n)

theorem signature (s : Sig) : s.size ≤ (Enc.sig s).mass := by
  have := names s.names
  have := names s.aux
  have := names s.roles
  have := names s.props
  simp only [Sig.size,Enc.sig,D.mass]; omega

theorem concept (c : Expr s) : c.units ≤ (Enc.expr c).mass := by
  unfold Enc.expr
  induction c <;> simp only [Term.units,Enc.term,Enc.leaf,Enc.unary,D.node,D.tag,Enc.test,
    D.mass] <;> omega

theorem law (r : RoleLaw s) : r.units ≤ (Enc.roleLaw r).mass := by
  cases r with
  | incl w a =>
    have := D.seq_length Enc.role w
    simp only [RoleLaw.units,Enc.roleLaw,D.tag,D.mass]; omega
  | apart => simp only [RoleLaw.units,Enc.roleLaw,D.tag,D.mass]; omega

theorem data (r : DataLaw s) : r.units ≤ (Enc.dataLaw r).mass := by
  cases r <;> simp only [DataLaw.units,Enc.dataLaw,D.tag,D.mass] <;> omega

theorem weight (t : Expr s × Expr s) :
    weight t ≤ (Enc.pairOf Enc.expr t).mass := by
  have := concept t.1
  have := concept t.2
  simp only [DL.weight,Enc.pairOf,D.mass]; omega

theorem key (k : Key s (Expr s)) :
    k.width+k.cls.units ≤ (Enc.key Enc.expr k).mass := by
  have := concept k.cls
  have := D.seq_length Enc.role k.obj
  have := D.seq_length Enc.prop k.dat
  simp only [Key.width,Enc.key,D.mass]; omega

theorem task (t : Input s) : t.size ≤ (Enc.input t).mass := by
  have := signature s
  have := charge _ _ t.roles law
  have := charge _ _ t.datas data
  have := charge _ _ t.sub weight
  have := charge _ _ t.here concept
  have := charge _ _ t.there concept
  have ks (l : List (Key s (Term s Empty Modality))) :
      total Key.width l+total (fun k => k.cls.units) l ≤ (D.seq (Enc.key Enc.expr) l).mass := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [total_cons,total_cons,D.seq,D.mass]; have := key k; omega
  have := ks t.keys
  rw [size_as_sum]
  simp only [Task.structureSize,Enc.input,Enc.task,D.mass]; omega

theorem occurrences (c : Concept s) : 2*c.parts.length ≤ (Code.concept c).mass := by
  induction c <;>
    simp only [Concept.parts,Code.concept,Enc.leaf,Enc.unary,D.node,List.length_cons,
      List.length_append,List.length_nil,D.mass] <;> omega

theorem count (l : List (Concept s)) :
    2*(pool l).length ≤ (D.seq Code.concept l).mass := by
  unfold pool
  induction l with
  | nil => simp
  | cons c l ih =>
    have := occurrences c
    rw [List.flatMap_cons,List.length_append,D.seq,D.mass]; omega

theorem items (l : List A) (f : A → List (Concept s)) (v : A → D)
    (h : ∀ a, (D.seq Code.concept (f a)).mass ≤ (v a).mass) :
    2*(pool (l.flatMap f)).length ≤ (D.seq v l).mass := by
  induction l with
  | nil => simp [pool]
  | cons i l ih =>
    have := Nat.le_trans (count (f i)) (h i)
    simp only [pool,List.flatMap_cons,List.flatMap_append,List.length_append,
      D.seq,D.mass] at *
    omega

theorem input (o : Document s) (q : Ask s) :
    s.names + 2*(q.tab o).length ≤ (D.pair (Code.document o) (Code.question q)).mass := by
  have l := items o.laws Law.roots Code.law (fun a => D.right_le (Code.law a))
  have r := items o.facts Fact.roots Code.fact (fun a => D.right_le (Code.fact a))
  have u : 2*(pool q.operands).length ≤ (Code.question q).mass := by
    cases q with
    | consistency => simp [pool,Ask.operands]
    | satisfiability a | instanceOf _ a =>
      have := occurrences a
      simp only [pool,Ask.operands,Code.question,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,D.mass]; omega
    | subclass a b =>
      have := occurrences a
      have := occurrences b
      simp only [pool,Ask.operands,Code.question,List.flatMap_cons,List.flatMap_nil,
        List.length_append,List.append_nil,D.mass]; omega
  have h := signature s
  unfold Sig.size at h
  simp only [Ask.tab,Ask.roots,Document.roots,pool,List.flatMap_append,List.length_append,
    Code.document,D.mass] at *
  omega

end ModalDL.OWL.Size
