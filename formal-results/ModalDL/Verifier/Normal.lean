import ModalDL.Verifier.Encoding

/-! Read arbitrary certificates, including malformed trees. Normalize
tags and indices before checking. The reader is a left inverse on
well-formed certificates, and every output has the required type. -/
namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {n m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y : D} {p q : Prog}

namespace Read
def fin (n : Nat) (x : D) : Fin (n+1) :=
  if h : x.nat ≤ n then ⟨x.nat,Nat.lt_succ_of_le h⟩ else 0
def tint (n : Nat) (x : D) : Class D n :=
  ⟨x.left,fin (n+n*n) x.right.left,fin (quota n) x.right.right⟩
def size (x : D) : Size := if x=.pair (.num 0) (.num 0) then .many else .few x.nat
def arrow (n : Nat) (x : D) : Arrow (Class D n) Edge :=
  ⟨tint n x.left,(x.right.left.left,x.right.left.right),decide (x.right.right=.num 1)⟩
def star (n : Nat) (x : D) : Star (Class D n) Edge :=
  ⟨tint n x.left,x.right.list.map (arrow n)⟩
def entry (n : Nat) (x : D) : Code.Record n := (star n x.left,size x.right)
def decorated (n : Nat) (x : D) := (entry n x.left,x.right)
def table (n : Nat) (x : D) := x.list.map (decorated n)

theorem fin_eq (i : Fin (n+1)) : fin n (Enc.fin i)=i := by
  apply Fin.ext
  simp [fin,Enc.fin,Nat.le_of_lt_succ i.isLt]

theorem tint_eq (z : Class D n) : tint n (Code.tint z)=z := by
  cases z
  simp only [tint,Code.tint,D.fst,D.snd,shades,fin_eq]

theorem arrow_eq (a : Arrow (Class D n) Edge) : arrow n (Code.arrow Code.tint a)=a := by
  rcases a with ⟨_,_,v⟩
  cases v <;> simp [arrow,Code.arrow,Code.edge,tint_eq,switch]

theorem star_eq (z : Star (Class D n) Edge) : star n (Code.star Code.tint z)=z := by
  cases z
  simp [star,Code.star,tint_eq,List.map_map,Function.comp_def,arrow_eq]

theorem entry_eq (z : Code.Record n) : entry n (Code.entry z)=z := by
  rcases z with ⟨a,k⟩
  cases k <;> simp [entry,Code.entry,star_eq,size,Code.size]

theorem table_eq (xs : List (Code.Record n × D)) : table n (.seq Code.decorated xs)=xs := by
  simp [table,List.map_map,Function.comp_def,decorated,Code.decorated,entry_eq]

end Read

namespace Normalize
def natural (z : Prog) := bin .add z no
def index (k z : Prog) := test (leq z k) yes (natural z) no
def tint (n z : Prog) :=
  both z.left (both (index (bin .add n (bin .mul n n)) z.right.left)
    (index (bin .add (bin .mul (num 6) n) yes) z.right.right))
def size (z : Prog) :=
  let inf := both no no
  test z inf inf (natural z)
def arrow (n z : Prog) :=
  both (tint n z.left) (both (both z.right.left.left z.right.left.right) (eq z.right.right yes))
def star (n z : Prog) := both (tint n z.left) (map z.right (arrow (outer n) current))
def entry (n z : Prog) := both (star n z.left) (size z.right)
def table (n z : Prog) := map (list z) (both (entry (outer n) current.left) current.right)

theorem index_eval (h : p.run x=.num n) (e : q.run x=y) :
    (index p q).run x=Enc.fin (Read.fin n y) := by
  by_cases k : y.nat ≤ n <;> simp [index,leq,Time.Op.run,yes,no,natural,h,e,Enc.fin,Read.fin,k]

theorem tint_eval (h : p.run x=.num n) (e : q.run x=y) :
    (tint p q).run x=Code.tint (Read.tint n y) := by
  unfold tint
  rw [run_both,run_both,run_left,e]
  refine Compiler.pair_congr rfl (Compiler.pair_congr ?_ ?_)
  · exact index_eval (n:=n+n*n) (by simp [Time.Op.run,h]) (by simp [e])
  · exact index_eval (n:=quota n) (by simp [Time.Op.run,h,yes,quota]) (by simp [e])

theorem size_eval (e : q.run x=y) : (size q).run x=Code.size (Read.size y) := by
  by_cases h : y=.pair (.num 0) (.num 0) <;>
    simp [size,Read.size,Code.size,Time.Op.run,natural,no,e,h]

theorem arrow_eval (h : p.run x=.num n) (e : q.run x=y) :
    (arrow p q).run x=Code.arrow Code.tint (Read.arrow n y) := by
  simp only [arrow,run_both,tint_eval h (show q.left.run x=y.left by rw [run_left,e]),eq,
    run_test,run_left,run_right,e,Read.arrow,Code.arrow,Code.edge,yes,no,run_num]
  split <;> simp_all [switch]

theorem star_eval (h : p.run x=.num n) (e : q.run x=y) :
    (star p q).run x=Code.star Code.tint (Read.star n y) := by
  have z : q.right.run x=y.right := by rw [run_right,e]
  apply Compiler.pair_congr (tint_eval h (by rw [run_left,e]))
  simp only [Read.star,D.seq_map]
  change D.seq (fun i => (arrow (outer p) current).run (.pair x i)) (q.right.run x).list = _
  rw [z]
  exact congrArg (fun f => D.seq f y.right.list) (funext fun i => arrow_eval (out h) rfl)

theorem entry_eval (h : p.run x=.num n) (e : q.run x=y) :
    (entry p q).run x=Code.entry (Read.entry n y) :=
  Compiler.pair_congr (star_eval h (by rw [run_left,e])) (size_eval (by rw [run_right,e]))

theorem table_eval (h : p.run x=.num n) (e : q.run x=y) :
    (table p q).run x=.seq Code.decorated (Read.table n y) :=
  map_to (list_eval e) (fun _ _ => Compiler.pair_congr (entry_eval (out h) rfl) rfl)

end Normalize
end ModalDL.Verifier
