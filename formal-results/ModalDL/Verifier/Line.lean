import ModalDL.Verifier.Ledger

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance Regex.Emit
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y w : D} {p r c z v q l : Prog} {a : Node s m} {e : Edge} {f : C s m}

theorem onYes {P : Prop} (h : p.run x=q.run x) (k : Yes r x P) :
    Yes (test p q r c) x P := by rw [Yes,run_test,if_pos h]; exact k

theorem onNo {P : Prop} (h : p.run x≠q.run x) (k : Yes c x P) :
    Yes (test p q r c) x P := by rw [Yes,run_test,if_neg h]; exact k

def unit (p e : Prog) :=
  allIn (rules p) (tests (op .length current.right) 1
    (implies (has (outer e) current.right.left) (has (outer e) current.left)) yes)
def empty (p e : Prog) :=
  allIn (rules p) (tests (op .length current.right) 0 (has (outer e) current.left) yes)

theorem unit_eval (h : p.run x=input t b u) (k : q.run x=Code.edge e) :
    Yes (unit p q) x (∀ a r, target t a [r] → Certificate.has e r → Certificate.has e a) := by
  let P : Node s m × List (Node s m) → Prop := fun z =>
    match z.2 with
    | [r] => Certificate.has e r → Certificate.has e z.1
    | _ => True
  have g : (∀ i ∈ (Regex.grammar t).rules, P i) ↔
      (∀ a r, target t a [r] → Certificate.has e r → Certificate.has e a) := by
    rw [← Regex.grammar_correct]
    refine ⟨fun z a r u => z (a,[r]) u,?_⟩
    rintro f ⟨a,_|⟨r,_|_⟩⟩ v
    · exact trivial
    · exact f a r v
    · exact trivial
  rw [← g]
  apply all_ok (rules_eval h)
  rintro ⟨a,_|⟨r,_|_⟩⟩ _
  · exact Yes.of_yes rfl trivial
  · apply onYes rfl
    exact (has_eval (l:=e) (a:=r) (out k) rfl).imp (has_eval (l:=e) (a:=a) (out k) rfl)
  · exact Yes.of_yes (by simp [Prog.tests,rule,Time.Op.run,yes,D.seq,D.list]) trivial

theorem empty_eval (h : p.run x=input t b u) (k : q.run x=Code.edge e) :
    Yes (empty p q) x (∀ a, target t a [] → Certificate.has e a) := by
  have g : (∀ i ∈ (Regex.grammar t).rules, i.2=[] → Certificate.has e i.1) ↔
      (∀ a, target t a [] → Certificate.has e a) := by
    rw [← Regex.grammar_correct]
    refine ⟨fun v a k => v (a,[]) k rfl,?_⟩
    rintro f ⟨a,r⟩ v (e : r=[])
    subst r; exact f _ v
  rw [← g]
  apply all_ok (rules_eval h)
  rintro ⟨a,_|_⟩ _
  · apply onYes rfl
    apply Yes.congr _ (imp_iff_right rfl).symm
    exact has_eval (l:=e) (a:=a) (out k) rfl
  · exact Yes.of_yes (by simp [Prog.tests,rule,Time.Op.run,yes,D.seq,D.list]) (by simp)

def apart (e : Prog) :=
  tests current.left 3
    (implies (has (outer e) (normalize current.right.left))
      (negate (has (outer e) (normalize current.right.right)))) yes

theorem apart_eval (k : q.run x=Code.edge e) (a : Ax s m) :
    Yes (apart q) (.pair x (Enc.ax a)) (disjoint e a) := by
  cases a <;> try exact Yes.of_yes rfl trivial
  rename_i a c
  apply onYes rfl
  exact (has_eval (l:=e) (out k) (norm_eval (a:=a) rfl)).imp
    (has_eval (l:=e) (out k) (norm_eval (a:=c) rfl)).not

def line (p z q l : Prog) :=
  bothTrue (has q (tag 2)) <| bothTrue (unit p q) <|
    bothTrue (forAxioms p (apart q)) (pass p z q l)

theorem line_eval (h : p.run x=input t b u) (g : z.run x=y)
    (k : q.run x=Code.edge e) (j : l.run x=w) : Yes (line p z q l) x (Line t b y e w) := by
  have v : Line t b y e w ↔ Certificate.has e (Node.universal (s:=s) (m:=m)) ∧
      (∀ a r, target t a [r] → Certificate.has e r → Certificate.has e a) ∧
      (∀ ax ∈ t, disjoint e ax) ∧ transfer t b y (Certificate.has e) w :=
    ⟨fun a => ⟨a.top,a.unit,a.apart,a.carry⟩,fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩⟩
  rw [v]
  exact (has_eval (l:=e) k rfl).and ((unit_eval h k).and
    ((all_ok (axioms_eval h) (fun a _ => apart_eval k a)).and
      (pass_eval (e:=e) false h g k j)))

end ModalDL.Verifier
