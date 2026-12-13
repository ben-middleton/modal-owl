import ModalDL.Time.Rename

namespace ModalDL.Time.Lowering
open DL Lower Roles Prog
variable {I J : Type}

def listing (a : Prog) := bin .range (op .length a) a

theorem listing_eval (l : List I) (f : I → D) {x a} (h : Prog.run a x = .seq f l) :
    (listing a).run x = Enc.directory l.length := by
  rw [listing,run_bin,run_op,h,seq_len,Op.run,D.fst,D.snd,D.number,Enc.directory_eq]
  exact congrArg D.indices (Nat.min_eq_left (D.seq_length f l))

theorem bind_length (l : List I) (f : I → D) {a u : Prog} {x} (g : a.run x = D.seq f l)
    (n : I → Nat)
    (h : ∀ i ∈ l, ((u.run (.pair x (f i))).list).length = n i) :
    ((bind a u).run x).list.length = total n l := by
  change (D.join (D.seq (fun y => u.run (.pair x y)) (a.run x).list).list).list.length = _
  simp only [D.join,D.list_seq,g,List.map_map,Function.comp_def,List.length_map,List.length_flatMap]
  unfold total
  congr 1
  exact List.map_congr_left h

def count := op .length copy
def items := listing copy
def item := bin .get current copy.outer
def width := bind copy (append current.left.left current.left.right.right.left)
def room := bind width copy.outer
def signature :=
  let roles := listing room
  let names := listing (both (num 0) room)
  both names (both (num 0) (both roles (num 0)))

variable (b : Batch)

theorem count_eval : count.run (Enc.batch b) = D.num b.count := by
  simp [count,Op.run,Enc.batch]

theorem items_eval : items.run (Enc.batch b) = D.seq Enc.fin (List.finRange b.count) := by
  have := listing_eval (List.finRange b.count) (fun i => Enc.seed (b.item i))
    (a:=copy) (x:=Enc.batch b) rfl
  rw [List.length_finRange] at this
  exact this

theorem item_eval (i : Fin b.count) :
    item.run (.pair (Enc.batch b) (Enc.fin i)) = Enc.seed (b.item i) := by
  simp [item,Enc.batch,Enc.fin,Op.run,List.getElem?_eq_getElem,i.isLt]

theorem width_eval : (width.run (Enc.batch b)).list.length = b.width := by
  refine bind_length (List.finRange b.count) (fun i => Enc.seed (b.item i)) rfl _ ?_
  intro i _
  simp [append,Enc.seed,Enc.sig,Op.run,Enc.directory]

theorem room_eval : (room.run (Enc.batch b)).list.length = b.width*b.count := by
  have len : ∀ x : D, (copy.outer.run (.pair (Enc.batch b) x)).list.length = b.count := by
    intro x
    simp [Enc.batch]
  change (D.join (D.seq (fun y => copy.outer.run (.pair (Enc.batch b) y))
    (width.run (Enc.batch b)).list).list).list.length = _
  simp only [D.join,D.list_seq,List.length_map,List.length_flatMap,List.map_map,
    Function.comp_def,len]
  have eq (l : List D) : (l.map (fun _ => b.count)).sum = l.length*b.count := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [eq,width_eval]

theorem list_range {u : Prog} {x : D} {n} (h : (u.run x).list.length = n) :
    (listing u).run x = Enc.directory n := by
  rw [listing,run_bin,run_op,Op.run,Op.run,D.fst,D.snd,D.number,
    Nat.min_eq_left (D.length_le _),h,Enc.directory_eq]

theorem sig_eval : signature.run (Enc.batch b) = Enc.sig b.sig := by
  have hn : ((both (num 0) room).run (Enc.batch b)).list.length = b.width*b.count+1 := by
    simp [D.list,room_eval]
  simp only [signature,run_both,list_range hn,list_range (room_eval b)]
  rfl

theorem len_eval (i : Fin b.count) :
    count.outer.run (.pair (Enc.batch b) (Enc.fin i)) = .num b.count :=
  count_eval b

def embed (j n a : Prog) := after (fold privateStep) (both (both j n) a)

theorem embed_eval (i : Fin b.count) (c : Concept (b.item i).sig) {x a j n}
    (hi : Prog.run j x = Enc.fin i) (hn : Prog.run n x = .num b.count)
    (hc : Prog.run a x = Enc.bare c) :
    (embed j n a).run x = Enc.expr ((b.symbols i).embed c) := by
  rw [embed,run_after,run_both,run_both,hi,hn,hc]
  exact rename_eval b i c

def law (j n a : Prog) :=
  let f := roleAt j n
  let w := a.right.left
  let r := a.right.right
  tests a.left 0 (tag 0 (both (map w (roleAt j.outer n.outer current)) (f r)))
    (tag 1 (both (f w) (f r)))

theorem law_eval (i : Fin b.count) (r : RoleLaw (b.item i).sig) {x a j n}
    (hi : Prog.run j x = Enc.fin i) (hn : Prog.run n x = .num b.count)
    (hr : Prog.run a x = Enc.roleLaw r) :
    (law j n a).run x = Enc.roleLaw (renameLaw (b.symbols i).prop r) := by
  cases r with
  | incl w r =>
    rw [law,run_tests,if_pos (by rw [run_left,hr]; rfl),run_tag,run_both,
      roleAt_eval b i r hi hn (by rw [run_right,run_right,hr]; rfl)]
    refine congrArg (fun p => D.tag 0 (.pair p _)) (map_to (a:=Enc.role) ?_ ?_)
    · rw [run_left,run_right,hr]; rfl
    · exact fun r _ => roleAt_eval b i r (by rw [run_outer,hi]) (by rw [run_outer,hn]) rfl
  | apart r t =>
    rw [law,run_tests,if_neg (by rw [run_left,hr]; change D.num 1 ≠ D.num 0; simp),
      run_tag,run_both,roleAt_eval b i r hi hn (by rw [run_left,run_right,hr]; rfl),
      roleAt_eval b i t hi hn (by rw [run_right,run_right,hr]; rfl)]
    rfl

end ModalDL.Time.Lowering
