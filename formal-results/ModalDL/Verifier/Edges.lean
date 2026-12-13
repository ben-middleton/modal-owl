import ModalDL.Verifier.Line

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance Regex.Emit
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y w : D} {p r c z v q l : Prog} {e : Edge} {f : C s m}

theorem decideAt {P : Prop} {i : Nat} :
    Yes (Prog.tests p i r q) x P ↔ if p.run x=.num i then Yes r x P else Yes q x P := by
  simp only [Yes,run_tests]
  split <;> rfl

theorem trivial_yes : Yes yes x True ↔ True := iff_true_intro accept

def passiveAt (z e w : Prog) :=
  Prog.tests current.left.left 7
    (implies (has (outer e) (normalize current.left.right.right))
      (implies (trueAt (outer w) current.right.left) (trueAt (outer z) current))) yes

theorem passive_eval (g : z.run x=y) (k : q.run x=Code.edge e) (j : l.run x=w) (a : C s m) :
    Yes (passiveAt z q l) (.pair x (Enc.concept a)) (passive y e w a) := by
  cases a <;> try exact Yes.of_yes rfl trivial
  rename_i n r c
  apply onYes rfl
  exact (has_eval (l:=e) (out k) (norm_eval (a:=r) rfl)).imp
    ((trueAt_eval (f:=c) (out j) rfl).imp (trueAt_eval (out g) rfl))

def reverse (p e : Prog) :=
  forRoles p (same (has (outer e) (inverse current)) (has (flip (outer e)) current))

theorem reverse_eval (h : p.run x=input t b u) (k : q.run x=Code.edge e) :
    Yes (reverse p q) x (∀ a : Node s m, Certificate.has e a.inv ↔ Certificate.has (marked e) a) := by
  apply forRoles_eval h
  intro a
  exact (has_eval (l:=e) (out k) (inv_eval (a:=a) rfl)).iff
    (has_eval (l:=marked e) (flip_eval (l:=e) (out k)) rfl)

def good (p z i : Prog) :=
  let e := i.right.left
  bothTrue (reverse p e) <| bothTrue (line p z.left e i.left) <|
  bothTrue (line p i.left (flip e) z.left) <|
  implies (negate i.right.right) (forTerms p (passiveAt i.left (flip e) z.left))

theorem good_eval {a : Item} {v : Local} (h : p.run x=input t b u)
    (k : z.run x=Code.star id v) (j : q.run x=Code.arrow id a) :
    Yes (good p z q) x (Good t b v a) := by
  have g : Good t b v a ↔
      (∀ i : Node s m, Certificate.has a.edge i.inv ↔ Certificate.has (marked a.edge) i) ∧
      Line t b v.src a.edge a.dest ∧ Line t b a.dest (marked a.edge) v.src ∧
      (a.joint≠true → ∀ c ∈ terms t, passive a.dest (marked a.edge) v.src c) :=
    ⟨fun g => ⟨g.inverse,g.forward,g.back,g.counted⟩,fun g => ⟨g.1,g.2.1,g.2.2.1,g.2.2.2⟩⟩
  rw [g]
  have e := edge j
  have a' : (flip q.right.left).run x=Code.edge (marked a.edge) := flip_eval (l:=a.edge) e
  apply (reverse_eval h e).and
  apply (line_eval h (source k) e (dest j)).and
  apply (line_eval h (dest j) a' (source k)).and
  apply (joint j).not.imp
  exact all_ok (subs_eval h) (fun c _ => passive_eval (dest j) a' (source k) c)

end ModalDL.Verifier
