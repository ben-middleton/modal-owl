import ModalDL.Short.Language
import ModalDL.OWL.Upper

namespace ModalDL.Short.Emit
open Time Prog Compiler DL OWL
variable {s : Sig}

def pairOf (r u v : Prog) := array
  [node (tag 1 r) (num 0) u,node (tag 1 (Builder.inv r)) (num 0) v]

theorem pair_eval {x : D} {a b c : Prog} {r : Role s} {q : State s}
    (h : a.run x=Enc.role r) (k : b.run x=name q) (v : c.run x=name (q.map Role.inv)) :
    (pairOf a b c).run x = .seq (Enc.arc Enc.role name) (orientations r q) := by
  simp only [pairOf,run_array_cons,run_array_nil,run_node,run_tag,Builder.inv_eval h,h,k,v]
  rfl

def emit :=
  let r := copy.right.right
  let w := copy.right.left
  let u := w.left
  tests copy.left 0 (tests r.left 2 (num 0)
    (tests (op .length w) 0 (pairOf r (num 0) (num 0))
      (tests (op .length w) 1 (pairOf r (tag 1 u) (tag 1 (Builder.inv u))) (num 0))))
    (num 0)

theorem emit_eval (l : RoleLaw s) :
    emit.run (Enc.roleLaw l) = .seq (Enc.arc Enc.role name) (edges l) := by
  cases l with
  | apart => rfl
  | incl w r =>
    let x := Enc.roleLaw (.incl w r)
    have z : copy.right.right.run x=Enc.role r := rfl
    have y : (op .length copy.right.left).run x=.num w.length := seq_len _ _
    have test : (copy.right.right.left.run x=.num 2) ↔ r=.top := by
      rw [run_left,z]; cases r <;> simp [Enc.role,D.tag]
    change emit.run x=_
    unfold emit
    simp only [run_tests,show copy.left.run x=.num 0 from rfl,if_true,test,y]
    by_cases t : r=.top
    · rw [if_pos t]
      rcases w with _|⟨_,_|_⟩ <;> simp [edges,t,D.seq]
    rw [if_neg t]
    rcases w with _|⟨a,_|⟨z',v⟩⟩
    · simp only [edges,t,if_false,List.length_nil,if_true]
      exact pair_eval z rfl rfl
    · simp only [edges,t,if_false,List.length_nil,List.length_cons,Nat.zero_add,
        D.num.injEq,Nat.one_ne_zero,if_true]
      apply pair_eval z rfl
      exact congrArg (fun d => D.tag 1 d)
        (Builder.inv_eval (r:=a) (p:=copy.right.left.left) (x:=x) rfl)
    · simp [edges,D.seq]

def routes (sig laws : Prog) :=
  let keys := Compiler.originals sig.right.right.left
  let rules := bind laws (after Builder.roles current)
  append (map keys (node (tag 1 current) (tag 1 current) (num 0)))
    (bind rules (after emit current))

theorem routes_eval {x : D} {u v : Prog} {ls : List (Law s)}
    (h : u.run x=Enc.sig s) (g : v.run x=.seq Code.law ls) :
    (routes u v).run x=.seq (Enc.arc Enc.role name) (arcs (ls.flatMap Law.roles)) :=
  app_eval (map_to (originals_eval s (by rw [run_left,run_right,run_right,h]; rfl))
    (fun _ _ => rfl))
    (bind_to (bind_to g (fun l _ => Builder.roles_eval l)) (fun l _ => emit_eval l))

def generate :=
  map (Compiler.originals copy.left.right.right.left)
    (node (tag 1 current) (array [num 0]) (outer (routes copy.left copy.right.left)))

theorem generate_eval (o : Document s) :
    generate.run (Code.document o)=Enc.oldBank (bank (o.laws.flatMap Law.roles)) := by
  unfold generate Enc.oldBank Enc.bank
  refine map_eval _ _ _ Enc.role _ _ (originals_eval s (roles:=copy.left.right.right.left) rfl) ?_
  intro a _
  exact pair_congr rfl (pair_congr rfl (routes_eval (x:=Code.document o) (ls:=o.laws) (u:=copy.left) (v:=copy.right.left) rfl rfl))

end ModalDL.Short.Emit
