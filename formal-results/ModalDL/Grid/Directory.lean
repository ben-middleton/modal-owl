import ModalDL.Grid.Nest

namespace ModalDL.Grid.Build
open Code DL Time Prog Compiler
variable {n : Nat} {w : List Bool} {x : D}

def input (n : Nat) (w : List Bool) := D.pair (Enc.directory n) (D.seq switch w)
def plus (i : Prog) (k : Nat) := bin .add i (num k)
def levels := op .length copy.left
def size := op .length copy.right
def alphabet (k : Prog) := bin .range k (array [copy,copy,copy,num 0,num 0,num 0])
def row := alphabet (plus levels 1)

theorem levels_eval (n w) : levels.run (input n w) = .num n := by
  simp [levels,input,Enc.directory,seq_len]

theorem size_eval (n w) : size.run (input n w) = .num w.length := by
  simp [size,input,seq_len]

theorem plus_eval {p : Prog} {k} (e : p.run x = .num k) (m) :
    (plus p m).run x = .num (k+m) := by rw [plus,run_bin,e]; rfl

theorem input_size (n w) : n+w.length ≤ (input n w).mass := by
  have h := D.seq_length Enc.fin (List.finRange n)
  have := D.seq_length switch w
  rw [List.length_finRange] at h
  rw [input,D.mass,Enc.directory]
  omega

theorem alphabet_eval {f : Prog} {k} (e : f.run x = .num k) (h : k ≤ 3*(x.mass+2)) :
    (alphabet f).run x = D.indices k := by
  have ok : min k ((array [copy,copy,copy,num 0,num 0,num 0]).run x).mass = k := by
    apply Nat.min_eq_left
    simp only [run_array_cons,run_copy,run_num,run_array_nil,D.mass,Nat.log2_zero]
    omega
  rw [alphabet,run_bin,e,Op.run,D.fst,D.snd,D.number,ok]

theorem row_eval (n w) : row.run (input n w) = .seq D.num (List.range (n+1)) :=
  alphabet_eval (plus_eval (levels_eval n w) 1) (by have := input_size n w; omega)

def signature :=
  let count := bin .mul (num 3) (plus levels 2)
  both (array [num 0]) (both (num 0) (both (alphabet count) (num 0)))

theorem signature_eval (n w) : signature.run (input n w) = Enc.sig (sig n) := by
  have k : (bin .mul (num 3) (plus levels 2)).run (input n w) = .num (3*(n+2)) := by
    rw [run_bin,plus_eval (levels_eval n w)]; rfl
  have e := alphabet_eval k (by have := input_size n w; omega)
  rw [← Enc.directory_eq] at e
  exact pair_congr rfl (pair_congr rfl (pair_congr e rfl))

def selectIndex (k : Prog) (s : Step) :=
  bin .add (bin .mul (num 3) k) (num (offset s))

theorem index_eval {f : Prog} {i : Fin (n+2)} (h : f.run x = .num i.val) (s) :
    (selectIndex f s).run x = Enc.fin (slot i s) := by
  rw [selectIndex,run_bin,run_bin,h]; rfl

def link (u v r : Prog) :=
  tag 0 (both (array [tag 0 u,tag 0 v]) (tag 0 r))

theorem link_eval {u v r : Prog} {a b c : Name n} (p : u.run x = Enc.fin a)
    (q : v.run x = Enc.fin b) (s : r.run x = Enc.fin c) :
    (link u v r).run x = Enc.roleLaw (chain a b c) := by
  simp only [link,run_tag,run_both,run_array_cons,run_array_nil,p,q,s]; rfl

def promotion :=
  let j := plus current 1
  let k := plus current 2
  let p := selectIndex current none
  let u d := selectIndex j (some d)
  let v d := selectIndex k (some d)
  array [link p p (selectIndex j none),link p (u false) (v false),link (u false) p (v false),
    link p (u true) (v true),link (u true) p (v true)]

theorem promote_eval (i : Fin n) :
    promotion.run (.pair x (Enc.fin i)) = D.seq Enc.roleLaw (level i) := by
  have p := index_eval (x:=.pair x (Enc.fin i)) (i:=i.castSucc.castSucc) (f:=current) rfl none
  have q := index_eval (x:=.pair x (Enc.fin i)) (i:=i.succ.castSucc)
    (f:=plus current 1) (plus_eval (k:=i.val) rfl 1) none
  have u (d) := index_eval (x:=.pair x (Enc.fin i)) (i:=i.castSucc.succ)
    (f:=plus current 1) (plus_eval (k:=i.val) rfl 1) (some d)
  have v (d) := index_eval (x:=.pair x (Enc.fin i)) (i:=i.succ.succ)
    (f:=plus current 2) (plus_eval (k:=i.val) rfl 2) (some d)
  exact pair_congr (link_eval p p q) (pair_congr (link_eval p (u false) (v false))
    (pair_congr (link_eval (u false) p (v false)) (pair_congr (link_eval p (u true) (v true))
      (pair_congr (link_eval (u true) p (v true)) rfl))))

def hierarchyProg : Level → Prog
  | .single => num 0
  | .double => append (lit (.seq Enc.roleLaw (first 0 false ++ first 0 true)))
      (bind copy.left promotion)

theorem hierarchy_eval (l n w) :
    (hierarchyProg l).run (input n w) = D.seq Enc.roleLaw (roles l n) := by
  cases l with
  | single => rfl
  | double =>
    exact app_eval rfl (bind_to (a:=Enc.fin) rfl (fun i _ => promote_eval i))

end ModalDL.Grid.Build
