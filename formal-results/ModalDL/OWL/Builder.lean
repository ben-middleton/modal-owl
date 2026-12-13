import ModalDL.OWL.Encoding

namespace ModalDL.OWL.Builder
open DL Time Time.Prog Time.Compiler
variable {s : Sig} {A : Type}

def pairList (xs : Prog) :=
  let i := current.outer
  let j := current
  let l := xs.outer.outer
  bind (Lowering.listing xs) (bind (Lowering.listing xs.outer)
    (tests (bin .le j i) 1 (num 0) (array [both (bin .get i l) (bin .get j l)])))

theorem pairList_eval {xs : Prog} {x a} {l : List A} (e : xs.run x = D.seq a l) :
    (pairList xs).run x = D.seq (Enc.pairOf a) (pairs l) := by
  unfold pairList pairs
  refine bind_to (Lowering.listing_eval _ _ e) ?_
  intro i _
  refine bind_to (Lowering.listing_eval l a (a:=xs.outer) (by rw [run_outer,e])) ?_
  intro j _
  simp only [run_tests,run_bin,run_current,run_outer,e,Enc.fin,seq_get,run_array_cons,
    run_array_nil,run_both]
  rw [Op.run,D.fst,D.snd,D.number,D.number]
  split
  · rename_i h
    rw [if_neg (Nat.not_lt_of_ge h)]
    rfl
  · rename_i h
    rw [if_pos (Nat.lt_of_not_ge h)]
    rfl

def gather := both tree (append first second)

theorem gather_node (h x y : D) (l r : List (Concept s))
    (u : sweep gather.run (.num 0) x = .seq Code.concept l)
    (v : sweep gather.run (.num 0) y = .seq Code.concept r) :
    sweep gather.run (.num 0) (.node h x y) =
      .pair (.node h x y) (.seq Code.concept (l++r)) := by
  refine sweep_node _ _ _ _ _ _ _ _ u v ?_ ?_
  · exact pair_congr rfl (app_eval (a:=Code.concept) rfl rfl)
  · have := D.seq_append Code.concept l r
    rw [D.mass,budget]; omega

theorem gather_eval (c : Concept s) :
    sweep gather.run (.num 0) (Code.concept c) = .seq Code.concept c.parts := by
  have z : sweep gather.run (.num 0) (.num 0) = .seq (@Code.concept s) [] := rfl
  induction c with
  | both a b ih jh | either a b ih jh =>
    exact gather_node _ _ _ _ _ ih jh
  | neg _ ih | some _ _ ih | only _ _ ih | card _ _ _ _ ih
  | possible _ ih | necessary _ ih =>
    simp only [Code.concept,Enc.unary]
    rw [gather_node _ _ _ _ _ ih z,List.append_nil]
    rfl
  | _ =>
    simp only [Code.concept,Enc.leaf]
    rw [gather_node _ _ _ _ _ z z]
    rfl

def roots (doc : Prog) := append (bind doc.right.left current.right) (bind doc.right.right current.right)

theorem roots_eval (o : Document s) {doc : Prog} {x} (e : doc.run x = Code.document o) :
    (roots doc).run x = .seq Code.concept o.roots := by
  have l : doc.right.left.run x = .seq Code.law o.laws := by rw [run_left,run_right,e]; rfl
  have r : doc.right.right.run x = .seq Code.fact o.facts := by rw [run_right,run_right,e]; rfl
  exact app_eval (bind_to l (fun _ _ => rfl)) (bind_to r (fun _ _ => rfl))

def makePool (rs : Prog) := bind rs (after (fold gather) (both (num 0) current))

theorem makePool_eval {rs : Prog} {x} {cs : List (Concept s)}
    (e : rs.run x = D.seq Code.concept cs) : (makePool rs).run x = D.seq Code.concept (pool cs) :=
  bind_to e (fun c _ => gather_eval c)

def even (p : Prog) := bin .mul (num 2) p
def named (p : Prog) := leaf 1 (even p)
def reference (tab arg : Prog) := leaf 1 (bin .add (even (bin .index arg tab)) (num 1))

theorem reference_eval {tab arg : Prog} {x : D} {t : Table s} {c}
    (ht : tab.run x = .seq Code.concept t) (hc : arg.run x = Code.concept c) :
    (reference tab arg).run x = Enc.expr (ref t c) := by
  simp only [reference,even,run_leaf,run_num,run_bin,ht,hc,Op.run,D.list_seq,D.fst,D.snd,
    D.number,idx_map _ Code.concept_inj]
  rfl

def join (xs : Prog) := Build.neg (Build.every (map xs (Build.neg current)))

theorem chain_eval (xs : List (Expr s)) :
    D.chain (D.tag 5) (Enc.leaf 0) (xs.map Enc.expr) = Enc.expr (.allOf xs) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,D.chain,ih]
    rfl

theorem join_eval {xs : Prog} {x} {l : List (Expr s)} (e : xs.run x = .seq Enc.expr l) :
    (join xs).run x = Enc.expr (union l) := by
  have g : (map xs (Build.neg current)).run x = D.seq Enc.expr (l.map Term.neg) :=
    map_to e (fun _ _ => rfl)
  rw [join,Build.neg,run_unary,Build.every,run_bin,run_both,g,Op.run,D.fst,D.snd,D.fst,D.snd,
    D.list_seq,show (tag 5).run x = D.tag 5 by rfl,
    show Build.top.run x = Enc.leaf 0 by rfl,chain_eval]
  rfl

end ModalDL.OWL.Builder
