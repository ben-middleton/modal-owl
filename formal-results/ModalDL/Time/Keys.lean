import ModalDL.Time.Rows

namespace ModalDL.Time.Compiler
open DL Prog Build
variable {s : Sig} {m : Nat}

def shared (all a b r : Prog) :=
  let link := someC (relabel r.outer) (named current)
  any (map all (andC (via a.outer link) (via b.outer link)))

theorem shared_eval {x : D} {all a b r : Prog} (i j : Fin s.names) (p : Role s)
    (l : all.run x = .seq Enc.fin (List.finRange s.names))
    (ha : a.run x = Enc.fin i) (hb : b.run x = Enc.fin j)
    (hr : r.run x = Enc.role p) :
    (shared all a b r).run x = Enc.concept (Target.shared (m:=m) i j p) := by
  unfold shared Target.shared
  refine any_eval (map_to l ?_)
  intro z _
  have rr := relabel_eval (m:=m) (r:=p) (p:=r.outer) (x:=.pair x (Enc.fin z)) (by rw [run_outer,hr])
  simp only [andC,via,someC,spoke,fwd,run_unary,run_node,run_tag,run_outer,ha,hb,rr]
  rfl

def keyRule (all k a b : Prog) :=
  let c := emit k.left
  let obj := every (map k.right.left (shared all.outer a.outer b.outer current))
  let dat := any (map k.right.right (enabled (both a.outer (both b.outer current))))
  sub (andC centre (andC (via a c) (andC (via b c) obj))) (orC (via a (named b)) dat)

theorem one_key {x : D} {all k a b : Prog} (i j : Fin s.names) (q : Key s (Plain s m))
    (l : all.run x = .seq Enc.fin (List.finRange s.names))
    (hk : k.run x = Enc.key Enc.plain q)
    (ha : a.run x = Enc.fin i) (hb : b.run x = Enc.fin j) :
    (keyRule all k a b).run x = Enc.ax (Target.keyRule q i j) := by
  have c := emit_eval (p:=k.left) (a:=q.cls) (x:=x) (by rw [run_left,hk]; rfl)
  have obj : (every (map k.right.left (shared all.outer a.outer b.outer current))).run x =
      Enc.concept (Target.C.every (q.obj.map (Target.shared (m:=m) i j))) := by
    refine every_eval (map_to (a:=Enc.role) (by rw [run_left,run_right,hk]; rfl) ?_)
    exact fun r _ => shared_eval i j r (by rw [run_outer,l]) (by rw [run_outer,ha])
      (by rw [run_outer,hb]) rfl
  have dat : (any (map k.right.right (enabled (both a.outer (both b.outer current))))).run x =
      Enc.concept (Target.C.any (q.dat.map fun p => Target.enabled (m:=m) ⟨i,j,p⟩)) := by
    refine any_eval (map_to (a:=Enc.prop) (by rw [run_right,run_right,hk]; rfl) ?_)
    intro p _
    simp only [enabled,run_leaf,run_tag,run_both,run_outer,ha,hb]
    rfl
  simp only [keyRule,sub,andC,orC,via,someC,fwd,spoke,named,object,rev,run_unary,
    run_tag,run_both,run_node,c,obj,dat,ha,hb]
  rfl

def keyRules :=
  bind (keys task) (bind names.outer (map names.outer.outer
    (keyRule names.outer.outer.outer current.outer.outer current.outer current)))

theorem keys_eval (t : Flat s m) :
    keyRules.run (Enc.flat t) = D.seq Enc.ax (Target.keyRules t) := by
  unfold keyRules Target.keyRules
  refine bind_to (a:=Enc.key Enc.plain) rfl ?_
  intro k _
  refine bind_to (a:=Enc.fin) rfl ?_
  intro a _
  refine map_to (a:=Enc.fin) rfl ?_
  exact fun b _ => one_key a b k rfl rfl rfl rfl

def roleRule :=
  let w := current.right.left
  let r := current.right.right
  tests current.left 0 (tests r.left 2 (sub top top)
    (incl (map w (relabel current)) (relabel r))) (apart (relabel w) (relabel r))

theorem role_eval (x) (r : RoleLaw s) :
    roleRule.run (.pair x (Enc.roleLaw r)) = Enc.ax (Target.roleRule (m:=m) r) := by
  cases r with
  | apart a b =>
    rw [roleRule,run_tests,if_neg (by change D.num 1 ≠ D.num 0; simp),
      apart,run_tag,run_both,relabel_eval (m:=m) (r:=a) rfl,relabel_eval (m:=m) (r:=b) rfl]
    rfl
  | incl w r =>
    rw [roleRule,run_tests,if_pos (by rfl),run_tests]
    by_cases h : r = .top
    · subst r
      rw [if_pos (by rfl)]; rfl
    have nz : current.right.right.left.run (.pair x (Enc.roleLaw (RoleLaw.incl w r))) ≠ .num 2 :=
      by cases r <;> simp_all [Enc.roleLaw,Enc.role,D.tag]
    rw [if_neg nz,incl,run_tag,run_both,relabel_eval (m:=m) (r:=r) rfl]
    have e : (map current.right.left (relabel current)).run (.pair x (Enc.roleLaw (.incl w r))) =
        .seq Enc.op (w.map (Target.relabel (m:=m))) :=
      map_to (a:=Enc.role) rfl (fun a _ => relabel_eval rfl)
    rw [e]
    cases r <;> first | rfl | contradiction

end ModalDL.Time.Compiler
