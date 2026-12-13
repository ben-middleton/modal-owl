import ModalDL.Time.Directories

namespace ModalDL.Time.Compiler
open DL Prog Build
variable {s : Sig} {m n : Nat} {I J : Type}

theorem column_inj (i j : Address.Column n m) : Enc.column i = Enc.column j ↔ i = j := by
  cases i <;> cases j <;> simp [Enc.column,D.tag,Enc.fin_inj]

def skip (a b p : Prog) := test a b (num 0) p

theorem skip_eval {x : D} {l r f : Prog} {a : I → D} {b : J → D}
    {g : I → List J} {xs : List I} {i : I} [DecidableEq I]
    (inj : ∀ i j, a i = a j ↔ i = j)
    (hl : l.run x = .seq a xs) (hr : r.run x = a i)
    (hf : ∀ j ∈ xs, f.run (.pair x (a j)) = .seq b (g j)) :
    (bind l (skip current r.outer f)).run x =
      .seq b ((xs.filter (fun j => decide (j ≠ i))).flatMap g) := by
  let choices (j : I) := if j = i then [] else g j
  have h : (xs.filter (fun j => decide (j ≠ i))).flatMap g = xs.flatMap choices := by
    clear hl hf
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp [choices] at ih
      by_cases e : j = i <;> simp [List.filter_cons,choices,e,ih]
  rw [h]
  apply bind_to hl
  intro j hj
  simp only [skip,run_test,run_current,run_outer,hr,inj,choices]
  split <;> first | rfl | exact hf j hj

def digitRules :=
  let r := step current
  append (array [func (fwd r),
    sub (andC centre (digit current)) (someC (rev r) (andC centre (neg (digit current))))])
    (bind columns.outer (skip current current.outer
      (carry (fwd r.outer) (digit current))))

theorem digitRules_eval (t : Flat s m) (i : Target.Digit s m) :
    digitRules.run (.pair (Enc.flat t) (Enc.column i)) = .seq Enc.ax (Target.digitRules i) := by
  unfold digitRules Target.digitRules
  refine app_eval rfl (skip_eval column_inj ?_ rfl ?_)
  · rw [run_outer,columns_eval]
  · exact fun j _ => carry_eval rfl rfl

def nameRules :=
  let r := spoke current
  array [func (fwd r),sub (object current) (onlyC (rev r) centre),sub centre (someC (fwd r) top)]

def layout :=
  let first := andC centre (every (map columns (neg (digit current))))
  let base := array [sub top (someC (fwd home) centre),
    incl (array [fwd home,rev home]) (fwd zone), sub first anchor]
  let digits := bind columns digitRules
  let individuals := bind people nameRules
  let sync := bind aligned (bind columns.outer (carry (fwd current.outer) (digit current)))
  append (append (append base digits) individuals) sync

theorem layout_eval (t : Flat s m) :
    layout.run (Enc.flat t) = .seq Enc.ax (Target.layout s m) := by
  unfold layout Target.layout
  refine app_eval (app_eval (app_eval ?_ (bind_to (columns_eval t)
    (fun i _ => digitRules_eval t i))) (bind_to (people_eval t) (fun _ _ => rfl))) ?_
  · have h : (every (map columns (neg (digit current)))).run (Enc.flat t) =
        Enc.concept (Target.C.every ((Address.columns s.names m).map
          fun j => (Target.digit (s:=s) j).neg)) :=
      every_eval (map_to (columns_eval t) (fun i _ => rfl))
    simp only [run_array_cons,run_array_nil,sub,run_tag,run_both,andC,run_node,h]
    rfl
  · apply bind_to (aligned_eval t)
    intro a _
    refine bind_to (a:=Enc.column) (by rw [run_outer,columns_eval]) ?_
    exact fun i _ => carry_eval rfl rfl

end ModalDL.Time.Compiler
