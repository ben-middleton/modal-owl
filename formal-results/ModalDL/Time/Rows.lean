import ModalDL.Time.Layout

namespace ModalDL.Time.Compiler
open DL Prog Build
variable {s : Sig} {m : Nat}

def dataAxiom (F : Prog → Prog) :=
  let p := F current.right.left
  let q := F current.right.right
  tests current.left 0 (dsub p q) (tests current.left 1
    (dapart p q) (drange p current.right.right))

theorem axiom_eval (f : P s → Target.Data s) (F : Prog → Prog) (x : D) (a : DataLaw s)
    (h : ∀ r p, Prog.run p (.pair x (Enc.dataLaw a)) = Enc.prop (s:=s) r →
      (F p).run (.pair x (Enc.dataLaw a)) = Enc.field (f r)) :
    (dataAxiom F).run (.pair x (Enc.dataLaw a)) = Enc.ax (Target.dataLaw (m:=m) f a) := by
  cases a with
  | sub r u =>
    rw [dataAxiom,run_tests,if_pos (by rfl),dsub,run_tag,run_both,h r _ rfl,h u _ rfl]
    rfl
  | apart r u =>
    rw [dataAxiom,run_tests,if_neg (by change D.num 1 ≠ .num 0; simp),run_tests,if_pos (by rfl),
      dapart,run_tag,run_both,h r _ rfl,h u _ rfl]
    rfl
  | range r t =>
    rw [dataAxiom,run_tests,if_neg (by change D.num 2 ≠ .num 0; simp),run_tests,
      if_neg (by change D.num 2 ≠ .num 1; simp),drange,run_tag,run_both,h r _ rfl]
    rfl

def sampleRules (a u : Prog) :=
  let k := u.right.right
  let r := u.right.left
  let shared := pool a u
  let st := stored a u.left
  let p := andC centre (data k st r)
  let q := via a (data k (main u.left) r)
  array [dsub shared st,sub top (neg (data (bin .add k (num 1)) shared r)),
    sub p q,sub (andC centre q) (data k st r)]

theorem sample_eval (i : Fin s.names) (v : Test s) {x a u}
    (ha : Prog.run a x = Enc.fin i) (hu : Prog.run u x = Enc.test v) :
    (sampleRules a u).run x = .seq Enc.ax (Target.sampleRules (m:=m) i v) := by
  have hv : u.left.run x = Enc.prop (s:=s) v.prop := by rw [run_left,hu]; rfl
  have m' := main_eval hv
  have s' := stored_eval ha hv
  simp only [sampleRules,dsub,sub,andC,neg,data,via,someC,spoke,fwd,Build.pool,run_array_cons,
    run_array_nil,run_tag,run_both,run_unary,run_node,run_leaf,run_num,run_bin,
    s',m',ha,hu,run_right,run_left]
  rfl

def shadowRules (g a u : Prog) :=
  let w := part g a u
  let k := u.right.right
  let r := u.right.left
  array [dsub w (pool a u), dsub w (shadow g a u.left),
    sub (andC (enabled g) (data k (stored a u.left) r)) (data k w r)]

theorem shadow_eval' (z : Target.Guard s) (i : Fin s.names) (v : Test s)
    {x g a u} (hg : Prog.run g x = Enc.guard z)
    (ha : Prog.run a x = Enc.fin i) (hu : Prog.run u x = Enc.test v) :
    (shadowRules g a u).run x = .seq Enc.ax (Target.shadowRules (m:=m) z i v) := by
  have hv : u.left.run x = Enc.prop (s:=s) v.prop := by rw [run_left,hu]; rfl
  have m' := shadow_eval hg ha hv
  have s' := stored_eval ha hv
  simp only [shadowRules,dsub,sub,andC,enabled,data,part,Build.pool,run_array_cons,
    run_array_nil,run_tag,run_both,run_node,run_leaf,run_num,s',m',hg,ha,hu,run_right,run_left]
  rfl

def separate (g : Prog) :=
  dapart (shadow g g.left g.right.right) (shadow g g.right.left g.right.right)

theorem separate_eval (z : Target.Guard s) {x g} (hg : Prog.run g x = Enc.guard z) :
    (separate g).run x = Enc.ax (m:=m) (.dapart (Target.shadow z z.left z.prop)
      (Target.shadow z z.right z.prop)) := by
  rw [separate,dapart,run_tag,run_both,
    shadow_eval (i:=z.left) (p:=z.prop) hg (by rw [run_left,hg]; rfl) (by simp [hg,Enc.guard]),
    shadow_eval (i:=z.right) (p:=z.prop) hg (by simp [hg,Enc.guard]) (by simp [hg,Enc.guard])]
  rfl

def dataRules :=
  let input := ds task
  let source := map input (dataAxiom main)
  let storedRows := bind names (append (map input.outer (dataAxiom (stored current.outer)))
    (bind observed.outer (sampleRules current.outer current)))
  let shadows := bind guards (append (array [separate current])
    (bind names.outer (append
      (map input.outer.outer (dataAxiom (shadow current.outer.outer current.outer)))
      (bind observed.outer.outer (shadowRules current.outer.outer current.outer current)))))
  append (append source storedRows) shadows

theorem data_eval (t : Flat s m) :
    dataRules.run (Enc.flat t) = D.seq Enc.ax (Target.dataRules t) := by
  unfold dataRules Target.dataRules
  refine app_eval (app_eval (map_to (a:=Enc.dataLaw) rfl ?_)
    (bind_to (names_eval t) ?_)) (bind_to (guards_eval t) ?_)
  · intro a _
    exact axiom_eval _ _ _ a (fun _ _ => main_eval)
  · intro i _
    refine app_eval (map_to (a:=Enc.dataLaw) rfl ?_)
      (bind_to (a:=Enc.test) (by rw [run_outer,observed_eval]) ?_)
    · intro a _
      exact axiom_eval _ _ _ a (fun _ _ => stored_eval (i:=i) rfl)
    · exact fun v _ => sample_eval i v rfl rfl
  · intro g _
    refine app_eval ?_ (bind_to (a:=Enc.fin) rfl ?_)
    · rw [run_array_cons,separate_eval g rfl]; rfl
    · intro i _
      refine app_eval (map_to (a:=Enc.dataLaw) rfl ?_)
        (bind_to (a:=Enc.test) (by rw [run_outer,run_outer,observed_eval]) ?_)
      · intro a _
        exact axiom_eval _ _ _ a (fun _ _ => shadow_eval (z:=g) (i:=i) rfl rfl)
      · exact fun v _ => shadow_eval' g i v rfl rfl rfl

end ModalDL.Time.Compiler
