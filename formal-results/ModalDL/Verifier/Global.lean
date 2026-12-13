import ModalDL.Verifier.Local

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {m n : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u : D} {p q z : Prog} {w : Code.Record n} {xs : Code.Sheet n}

def goal : Ax s m → List (C s m)
  | .nonempty c => [c]
  | _ => []

def goals (t : Theory s m) := C.anchor :: t.flatMap goal

theorem goal_iff (c) : c ∈ goals t ↔ c=.anchor ∨ Ax.nonempty c ∈ t := by
  rw [goals,List.mem_cons]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨a,j,k⟩ := List.mem_flatMap.mp h
    cases a <;> simp only [goal,List.not_mem_nil,List.mem_singleton] at k
    subst c; assumption
  · exact fun k => List.mem_flatMap.mpr ⟨_,k,by simp [goal]⟩

def Coherent (t : Theory s m) (b : Bank (Node s m)) (x y : Code.Record n) :=
  let w := x.1.src
  let z := y.1.src
  transfer t b w.raw (fun r => r=.universal) z.raw ∧
    (holds w.raw (C.anchor (s:=s) (m:=m)) → holds z.raw (C.anchor (s:=s) (m:=m)) →
      Class.one w ∧ w=z)

def Global (t : Theory s m) (b : Bank (Node s m)) (xs : Code.Sheet (degree t)) :=
  Checked xs Class.one (degree t) revEdge ∧
  (∀ z ∈ xs, z.2.has 1) ∧
  (∀ z ∈ xs, ∀ a ∈ xs, Coherent t b z a) ∧
  (∀ c ∈ goals t, ∃ z ∈ xs, holds z.1.src.raw c)

def demand (p : Prog) := both (leaf 13)
  (bind (axioms p) (Prog.tests current.left 1 (array [current.right]) no))

theorem demand_eval (h : p.run x=input t b u) :
    (demand p).run x=.seq Enc.concept (goals t) :=
  Compiler.pair_congr rfl (bind_to (axioms_eval h) (fun i _ => by cases i <;> rfl))

def coherent (p a c : Prog) :=
  let z := a.left.left
  let w := c.left.left
  let anc := leaf 13
  bothTrue (pass p z.left inf w.left true)
    (implies (trueAt z.left anc) (implies (trueAt w.left anc) (bothTrue (single z) (colourEq z w))))

theorem coherent_eval {a : Code.Record n} (h : p.run x=input t b u)
    (k : q.run x=Code.entry w) (g : z.run x=Code.entry a) :
    Yes (coherent p q z) x (Coherent t b w a) := by
  have l := source (entry_ok k)
  have r := source (entry_ok g)
  apply (pass_eval (e:=loopAt (.num 0)) true h (raw l) rfl (raw r)).and
  apply Yes.imp
  · exact trueAt_eval (raw l) rfl
  apply Yes.imp
  · exact trueAt_eval (raw r) rfl
  exact (single_eval l).and (sameColour l r)

def global (p xs : Prog) :=
  bothTrue (ledger (maxDegree p) xs) <|
  bothTrue (allIn xs (amount current.right yes)) <|
  bothTrue (allIn xs (allIn (outer xs) (coherent (outer (outer p)) (outer current) current)))
    (allIn (demand p) (anyIn (outer xs) (trueAt current.left.left.left (outer current))))

theorem global_eval {xs : Code.Sheet (degree t)} (h : p.run x=input t b u)
    (g : z.run x=.seq Code.entry xs) : Yes (global p z) x (Global t b xs) := by
  apply (ledger_eval (maxDegree_eval h) g).and
  apply Yes.and
  · exact all_ok g (fun i _ => amount_eval (a:=i.2) rfl rfl)
  apply Yes.and
  · apply all_ok g
    intro i _
    exact all_ok (out g) (fun j _ => coherent_eval (w:=i) (a:=j) (out (out h)) rfl rfl)
  · apply all_ok (demand_eval h)
    intro c _
    exact some_ok (out g) (fun i _ => trueAt_eval (y:=i.1.src.raw) rfl rfl)

theorem accept_iff {d : DataMap} {xs : Code.Sheet (degree t)} :
    (system t b d).Accept xs ↔
    Global t b xs ∧ ∀ i ∈ xs, Allowed t b d (i.1.map Class.raw) := by
  constructor
  · intro g
    refine ⟨⟨g.checked,g.positive,fun x h y k => ⟨g.pair _ h _ k,g.unique _ h _ k⟩,?_⟩,g.legal⟩
    exact fun c k => g.witness _ ⟨c,(goal_iff _).mp k,rfl⟩
  · rintro ⟨⟨c,z,k,h⟩,f⟩
    refine ⟨c,z,f,fun x a y b => (k x a y b).1,fun x a y b => (k x a y b).2,?_⟩
    rintro _ ⟨i,e,rfl⟩
    exact h _ ((goal_iff i).mpr e)

end ModalDL.Verifier
