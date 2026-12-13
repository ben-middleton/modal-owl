import ModalDL.Verifier.DataProof

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u : D} {p z : Prog} {w : Local}

def Structural (t : Theory s m) (b : Bank (Node s m)) (z : Local) :=
  (∀ r, target t r [] → Certificate.has (loopAt z.src) r) ∧
  Line t b z.src (loopAt z.src) z.src ∧
  (∀ r : Node s m, Certificate.has (loopAt z.src) r.inv ↔ Certificate.has (loopAt z.src) r) ∧
  (∀ i ∈ z.list, Good t b z i) ∧
  start b z.src (.base .bot) .bot true ∧
  final t b z.src ∧
  (∀ c ∈ terms t, evaluate b z c) ∧
  (∀ a ∈ t, Certificate.checkAx z.src a)

theorem structural_iff {d} : Allowed t b d w ↔
    Structural t b w ∧ ∃ f, DataOK t d w.src f :=
  ⟨fun g => ⟨⟨g.self,g.line,g.inverse,g.edges,g.reject,g.finish,g.concepts,g.laws⟩,g.data⟩,
   fun ⟨g,h⟩ => ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,
     g.2.2.2.2.2.1,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2,h⟩⟩

def structural (p z : Prog) :=
  let a := z.left
  let e := reflexive a
  bothTrue (empty p e) <| bothTrue (line p a e a) <| bothTrue (reverse p e) <|
  bothTrue (allIn z.right (good (outer p) (outer z) current)) <|
  bothTrue (beginAt p a (tag 0 (tag 3)) (leaf 12) yes) <|
  bothTrue (finish p a) <|
  bothTrue (forTerms p (concept p z)) (forAxioms p (checkAx z))

theorem structural_eval (h : p.run x=input t b u) (k : z.run x=Code.star id w) :
    Yes (structural p z) x (Structural t b w) := by
  have j : z.left.run x=w.src := source k
  have a : (reflexive z.left).run x=Code.edge (loopAt w.src) := refl_eval j
  apply (empty_eval h a).and
  apply (line_eval h j a j).and
  apply (reverse_eval h a).and
  apply Yes.and
  · exact all_ok (arrows k) (fun i _ => good_eval (out h) (out k) rfl)
  apply Yes.and
  · exact begin_eval h j rfl rfl rfl
  apply (finish_eval h j).and
  exact (all_ok (subs_eval h) (fun f _ => concept_eval h k f)).and
    (all_ok (axioms_eval h) (fun a _ => checkAx_eval k a))

abbrev Book (n : Nat) := List (Code.Record n × D)
def checkedRow (v p z : Prog) :=
  let a := strip z.left.left
  bothTrue (structural p a) (Data.submit v p a.left z.right)

def CheckedRow (v : Prog) (t : Theory s m) (b : Bank (Node s m)) (u : D)
    (a : Code.Record (degree t) × D) :=
  Structural t b (a.1.1.map Class.raw) ∧ Data.Certified v t u a.1.1.src.raw a.2

theorem checkedRow_eval (v : Prog) {a : Code.Record (degree t) × D} (h : p.run x=input t b u)
    (k : z.run x=Code.decorated a) :
    Yes (checkedRow v p z) x (CheckedRow v t b u a) := by
  have g := strip_eval (entry_ok (fst k))
  exact (structural_eval h g).and (Data.submit_eval v h (fst g) (snd k))

end ModalDL.Verifier
