import ModalDL.Verifier.Symbols

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y w : D} {p r c z v q l : Prog} {a : Node s m} {f : C s m}

def addresses (p g : Prog) :=
  forRoles p (forTerms (outer p) (forPolarity g))
def up (p : Prog) := outer (outer (outer p))
def role := outer (outer current)
def cls := outer current
def triple (x : D) (a : Node s m) (c : C s m) (v : Bool) :=
  D.pair (.pair (.pair x (Enc.orient a)) (Enc.concept c)) (switch v)

theorem addresses_eval {g} {P : Node s m → C s m → Bool → Prop} (h : p.run x=input t b u)
    (k : ∀ a, ∀ c ∈ terms t, ∀ v, Yes g (triple x a c v) (P a c v)) :
    Yes (addresses p g) x (∀ a, ∀ c ∈ terms t, ∀ v, P a c v) := by
  apply forRoles_eval h
  intro a
  apply all_ok (out (subs_eval h))
  intro c i
  exact polarity_eval (k a c i)

def afterStep (z w r c v : Prog) :=
  implies (watch z r c v current.left) (watch w r c v current.right.right)

def terminal (p z r c v : Prog) :=
  let m := machine p r
  bothTrue (allIn m.right.left (implies (watch (outer z) (outer r) (outer c) (outer v) current)
      (same (trueAt (outer z) (outer c)) (outer v))))
    (allIn m.right.right (implies (eq current.right.left no)
      (afterStep (outer z) (outer z) (outer r) (outer c) (outer v))))

def finish (p z : Prog) := addresses p (terminal (up p) (up z) role cls current)

theorem afterStep_eval {i : Arc (b.machine a).Q (Node s m)} {d : Bool}
    (j : current.run x=Enc.arc Enc.orient (b.name a) i)
    (hz : z.run x=y) (hw : l.run x=w) (hr : r.run x=Enc.orient a)
    (hc : c.run x=Enc.concept f) (hv : v.run x=switch d) :
    Yes (afterStep z l r c v) x (tracks y a f d (b.name a i.src) → tracks w a f d (b.name a i.dst)) :=
  (watch_eval hz hr hc hv (fst j)).imp (watch_eval hw hr hc hv (snd (snd j)))

theorem epsilon {d : Option (Node s m)} (e : p.run x=Enc.symbol Enc.orient d) :
    Yes (eq p no) x (d=none) := by
  apply (equal e rfl).congr
  cases d <;> simp [Enc.symbol,no,D.tag]

theorem terminal_eval {d : Bool} (h : p.run x=input t b u) (hz : z.run x=y)
    (hr : r.run x=Enc.orient a) (hc : c.run x=Enc.concept f) (hv : v.run x=switch d) :
    Yes (terminal p z r c v) x
      ((∀ q ∈ (b.machine a).final, tracks y a f d (b.name a q) → (holds y f ↔ d=true)) ∧
       (∀ i ∈ (b.machine a).arcs, i.sym=none → tracks y a f d (b.name a i.src) →
          tracks y a f d (b.name a i.dst))) := by
  have k := machine_eval h hr
  apply Yes.and
  · apply all_ok (fst (snd k))
    intro j _
    exact (watch_eval (out hz) (out hr) (out hc) (out hv) rfl).imp
      ((trueAt_eval (out hz) (out hc)).iff (isTrue (out hv)))
  · apply all_ok (snd (snd k))
    intro j _
    have g (x : D) : current.run (.pair x (Enc.arc Enc.orient (b.name a) j))=
        Enc.arc Enc.orient (b.name a) j := rfl
    exact (epsilon (fst (snd (g x)))).imp (afterStep_eval (b:=b) (i:=j) (g x)
      (out hz) (out hz) (out hr) (out hc) (out hv))

theorem finish_eval (h : p.run x=input t b u) (k : z.run x=y) :
    Yes (finish p z) x (final t b y) := by
  apply addresses_eval h
  intro a c i v
  exact terminal_eval (out (out (out h))) (out (out (out k))) rfl rfl rfl

def follows (silent : Bool) (e token : Prog) :=
  bothTrue (negate (eq token no)) (if silent then eq token.right (tag 2) else has e token.right)

def across (p z e w r c v : Prog) (silent : Bool) :=
  allIn (machine p r).right.right
    (implies (follows silent (outer e) current.right.left)
      (afterStep (outer z) (outer w) (outer r) (outer c) (outer v)))

def pass (p z e w : Prog) (silent := false) :=
  addresses p (across (up p) (up z) (up e) (up w) role cls current silent)

def allow (silent : Bool) (e : Edge) (a : Node s m) :=
  if silent then a=.universal else Certificate.has e a

theorem follows_eval (silent : Bool) {e : Edge} {d : Option (Node s m)}
    (k : z.run x=.pair e.1 e.2) (h : p.run x=Enc.symbol Enc.orient d) :
    Yes (follows silent z p) x (reads (allow silent e) d) := by
  cases d with
  | none =>
    apply Yes.of_no _ id
    simp [follows,bothTrue,negate,eq,no,yes,h,Enc.symbol]
  | some r =>
    have j : p.right.run x=Enc.orient r := snd h
    have l := (epsilon h).not
    have g : Yes (if silent then eq p.right (tag 2) else has z p.right) x (allow silent e r) := by
      cases silent with
      | true => exact equal_as Regex.Emit.orient_inj j rfl
      | false => exact has_eval k j
    exact (l.and g).congr (and_iff_right (by simp))

theorem across_eval {d : Bool} {e : Edge} (silent : Bool)
    (h : p.run x=input t b u) (hz : z.run x=y) (he : q.run x=.pair e.1 e.2)
    (hw : l.run x=w) (hr : r.run x=Enc.orient a) (hc : c.run x=Enc.concept f)
    (hv : v.run x=switch d) :
    Yes (across p z q l r c v silent) x
      (∀ i ∈ (b.machine a).arcs, reads (allow silent e) i.sym →
        tracks y a f d (b.name a i.src) → tracks w a f d (b.name a i.dst)) := by
  apply all_ok (snd (snd (machine_eval h hr)))
  intro j _
  have g : current.run (.pair x (Enc.arc Enc.orient (b.name a) j))=
      Enc.arc Enc.orient (b.name a) j := rfl
  exact (follows_eval silent (e:=e) (out he) (fst (snd g))).imp
    (afterStep_eval (b:=b) (i:=j) g (out hz) (out hw) (out hr) (out hc) (out hv))

theorem pass_eval {e : Edge} (silent : Bool)
    (h : p.run x=input t b u) (hz : z.run x=y) (he : q.run x=.pair e.1 e.2) (hw : l.run x=w) :
    Yes (pass p z q l silent) x (transfer t b y (allow silent e) w) := by
  apply addresses_eval h
  intro a c i v
  exact across_eval (e:=e) silent (out (out (out h))) (out (out (out hz)))
    (out (out (out he))) (out (out (out hw))) rfl rfl rfl

end ModalDL.Verifier
