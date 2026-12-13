import ModalDL.Verifier.Directory

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y : D} {p r c z v q : Prog} {a : Node s m} {f : C s m}

def machine (p r : Prog) := bin .get (bin .index r (symbols p)) p.right.right
def automaton (b : Bank (Node s m)) (a : Node s m) :=
  Enc.automaton Enc.orient (b.machine a) (b.name a)

theorem machine_eval (h : p.run x=input t b u) (e : r.run x=Enc.orient a) :
    (machine p r).run x=automaton b a := by
  let i : Fin (alphabet s m).length :=
    ⟨(alphabet s m).idxOf a,List.idxOf_lt_length (mem_alphabet a)⟩
  have k : (bin .index r (symbols p)).run x=.num i := by
    rw [run_bin,e,symbols_eval h,Time.Op.run,D.fst,D.snd,D.list_seq,
      Compiler.idx_map _ Regex.Emit.orient_inj]
  have z : p.right.right.run x=.seq (automaton b) (alphabet s m) := snd (snd h)
  rw [machine,get (i:=i) z k,show (alphabet s m).get i=a from at_idx (mem_alphabet a)]

def trueAt (z c : Prog) := contains (tag 0 c) z
def has (e r : Prog) := contains (tag 1 r) e.left
def watch (z r c v q : Prog) := contains (tag 2 (both r (both c (both v q)))) z
def beginAt (p z r c v : Prog) := watch z r c v (machine p r).left
def flip (e : Prog) := both e.right e.left
def reflexive (z : Prog) := both z z

theorem trueAt_eval (k : z.run x=y) (h : c.run x=Enc.concept f) :
    Yes (trueAt z c) x (holds y f) :=
  mem (show (tag 0 c).run x=key (.term f) by rw [run_tag,h]; rfl) k

theorem has_eval {l : Edge} (k : z.run x=.pair l.1 l.2) (h : r.run x=Enc.orient a) :
    Yes (has z r) x (Certificate.has l a) :=
  mem (show (tag 1 r).run x=key (.self a) by rw [run_tag,h]; rfl) (fst k)

theorem watch_eval {w : Bool} {j : D} (k : z.run x=y) (e : r.run x=Enc.orient a)
    (h : c.run x=Enc.concept f) (g : v.run x=switch w) (l : q.run x=j) :
    Yes (watch z r c v q) x (tracks y a f w j) :=
  mem (show (tag 2 (both r (both c (both v q)))).run x=key (.watch a f w j) by
    simp only [run_tag,run_both,e,h,g,l]; rfl) k

theorem begin_eval {w : Bool} (h : p.run x=input t b u) (k : z.run x=y)
    (e : r.run x=Enc.orient a) (i : c.run x=Enc.concept f) (g : v.run x=switch w) :
    Yes (beginAt p z r c v) x (start b y a f w) :=
  watch_eval k e i g (fst (machine_eval h e))

theorem flip_eval {l : Edge} (k : z.run x=.pair l.1 l.2) :
    (flip z).run x=.pair (marked l).1 (marked l).2 :=
  Compiler.pair_congr (snd k) (fst k)
theorem refl_eval (k : z.run x=y) :
    (reflexive z).run x=.pair (loopAt y).1 (loopAt y).2 :=
  Compiler.pair_congr k k

def forRoles (p g : Prog) := allIn (symbols p) g
def forTerms (p g : Prog) := allIn (subs p) g
def forAxioms (p g : Prog) := allIn (axioms p) g
def forPolarity (g : Prog) := allIn (array [no,yes]) g

theorem forRoles_eval {g} {P : Node s m → Prop} (h : p.run x=input t b u)
    (k : ∀ a, Yes g (.pair x (Enc.orient a)) (P a)) :
    Yes (forRoles p g) x (∀ a, P a) :=
  (all_ok (symbols_eval h) (P:=P) (fun a _ => k a)).congr
    ⟨fun l a => l a (mem_alphabet _),fun l a _ => l a⟩

theorem polarity_eval {g} {P : Bool → Prop}
    (k : ∀ a, Yes g (.pair x (switch a)) (P a)) :
    Yes (forPolarity g) x (∀ a, P a) :=
  (all_ok (show (array [no,yes]).run x=.seq switch [false,true] from rfl) (P:=P)
    (fun a _ => k a)).congr ⟨fun l a => l a (by cases a <;> simp),fun l a _ => l a⟩

end ModalDL.Verifier
