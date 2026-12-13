import ModalDL.Verifier.Concepts

namespace ModalDL.Verifier.Data
open DL Roles Target Time Prog Certificate Certificate.Values Balance
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y w : D} {p r c z v q l : Prog} {a : Col} {xs : List Col}

def encode (a : Col) := D.pair a.1 a.2
def uses (k a : Prog) := bothTrue (negate (eq k no)) (contains k a.right)

theorem uses_eval {f : Target.Data s} (k : q.run x=Enc.field f) (h : z.run x=encode a) :
    Yes (uses q z) x (Values.uses f a) :=
  (equal_as field_inj (j:=none) k rfl).not.and (mem k (snd h))

def law (z : Prog) :=
  let lhs := uses current.right.left (outer z)
  let rhs := uses current.right.right (outer z)
  Prog.tests current.left 5 (implies lhs rhs) <|
  Prog.tests current.left 6 (implies lhs (negate rhs)) <|
  Prog.tests current.left 7 (implies lhs (contains current.right.right (outer z).left)) yes

theorem law_eval (k : z.run x=encode a) (i : Ax s m) :
    Yes (law z) (.pair x (Enc.ax i)) (Values.law a i) := by
  cases i <;> simp only [law,decideAt,run_left,run_current,Enc.ax,D.tag,D.fst,D.num.injEq,
    Nat.reduceEqDiff,↓reduceIte,Values.law,trivial_yes]
  · exact (uses_eval rfl (out k)).imp (uses_eval rfl (out k))
  · exact (uses_eval rfl (out k)).imp (uses_eval rfl (out k)).not
  · exact (uses_eval rfl (out k)).imp (mem rfl (fst (out k)))

def countData (xs p i : Prog) :=
  count xs (bothTrue (uses (outer p) current) (contains (outer i) current.left))

theorem countData_eval {f : Target.Data s} {i} (k : q.run x=Enc.field f)
    (h : z.run x=.seq encode xs) (e : r.run x=.num i) :
    (countData z q r).run x=.num (takeCount xs (Values.qualifies f i)) := by
  apply counted h
  intro a _
  exact (uses_eval (a:=a) (out k) rfl).and (mem (out e) rfl)

def check (w xs : Prog) :=
  Prog.tests tagOf 9 (same (trueAt (outer w) current)
    (leq arg.right.right (countData (outer xs) arg.left arg.right.left))) yes

theorem check_eval (k : v.run x=w) (h : z.run x=.seq encode xs) (c : C s m) :
    Yes (check v z) (.pair x (Enc.concept c)) (Values.check w xs c) := by
  cases c <;> simp only [check,decideAt,tagOf,run_left,run_current,Enc.concept,Enc.unary,Enc.leaf,
    D.node,D.tag,D.fst,D.num.injEq,Nat.reduceEqDiff,↓reduceIte,Values.check,trivial_yes]
  exact (trueAt_eval (out k) rfl).iff (le rfl (countData_eval rfl (out h) rfl))

def row (p w xs : Prog) :=
  bothTrue (allIn xs (forAxioms (outer p) (law current))) (forTerms p (check w xs))

theorem row_eval (g : p.run x=input t b u) (k : v.run x=w) (h : z.run x=.seq encode xs) :
    Yes (row p v z) x (Values.Row t w xs) := by
  have e : Values.Row t w xs ↔ (∀ a ∈ xs, ∀ i ∈ t, Values.law a i) ∧
      (∀ c ∈ terms t, Values.check w xs c) :=
    ⟨fun f => ⟨f.laws,f.tests⟩,fun f => ⟨f.1,f.2⟩⟩
  rw [e]
  apply Yes.and
  · apply all_ok h
    intro a _
    exact all_ok (axioms_eval (out g)) (fun i _ => law_eval rfl i)
  exact all_ok (subs_eval g) (fun c _ => check_eval k h c)

def pattern (p z : Prog) :=
  map (ranges p) (both current (test (contains current (outer z).left) yes yes no))

theorem pattern_eval (g : p.run x=input t b u) (k : z.run x=encode a) :
    (pattern p z).run x=.seq signed (Values.pattern t a) := by
  apply map_to (ranges_eval g)
  intro i _
  have e : Yes (contains current (outer z).left) (.pair x (.num i)) (bit a.1 i) :=
    mem rfl (fst (out k))
  unfold Yes at e
  unfold signed
  open Classical in
    by_cases h : bit a.1 i <;> simp [yes,no,e,h,switch]

theorem signed_inj (x y) : signed x=signed y ↔ x=y := by
  have e (a b : Bool) : switch a=switch b ↔ a=b := ⟨switch_inj _ _,congrArg _⟩
  cases x; cases y
  simp [signed,e]

def amount (p xs a : Prog) :=
  count xs (eq (pattern (outer p) current) (pattern (outer p) (outer a)))

theorem amount_eval (g : p.run x=input t b u) (h : q.run x=.seq encode xs) (k : z.run x=encode a) :
    (amount p q z).run x=.num (Values.amount t xs a) := by
  apply counted h
  intro i _
  exact equal_as (Regex.Emit.seq_injective signed_inj)
    (pattern_eval (out g) rfl) (pattern_eval (out g) (out k))

def call (p xs a : Prog) := both p.left (both (pattern p a) (amount p xs a))

theorem call_eval (g : p.run x=input t b u) (h : q.run x=.seq encode xs) (k : z.run x=encode a) :
    (call p q z).run x=request u (Values.pattern t a) (Values.amount t xs a) :=
  Compiler.pair_congr (fst g) (Compiler.pair_congr (pattern_eval g k) (amount_eval g h k))

end ModalDL.Verifier.Data
