import ModalDL.Grid.Directory

namespace ModalDL.Grid.Build
open Code Time Prog Compiler
variable {n : Nat} {w : List Bool} {x : D}

def route : Route → D
  | .here => .num 0 | .far => .num 1
  | .shift false => .num 2 | .shift true => .num 3

def instr (r : Rule) := D.pair (route r.kind)
  (.pair (Enc.bare (compile 0 r.pre)) (Enc.bare (compile 0 r.post)))

theorem same (n : Nat) (p) :
    Enc.bare (compile n p) = Enc.bare (compile 0 p) := by
  induction p with
  | neg _ ih | some _ _ ih => simp only [compile,Enc.bare,ih] <;> rfl
  | both _ _ ih jh => simp only [compile,Enc.bare,ih,jh]
  | _ => rfl

def repeatZero (k : Prog) := map (bin .range k copy) (num 0)

theorem repeat_eval {k : Prog} {i} (e : k.run x = .num i) (l : i ≤ x.mass) :
    (repeatZero k).run x = D.seq Enc.fin (steps n i) := by
  have h : (bin .range k copy).run x = D.seq D.num (List.range i) := by
    rw [run_bin,e,run_copy,Op.run,D.fst,D.snd,D.number,Nat.min_eq_left l]; rfl
  have b := map_eval _ _ _ _ _ (fun _ => Enc.fin (base n none)) h
    (fun _ _ => (rfl : (num 0).run _ = _))
  have q : (List.range i).map (fun _ => base n none) = steps n i := by simp [steps,List.map_const']
  rw [← q,D.seq_map]
  exact b

def detours (d : Bool) :=
  let i := current.outer
  let j := current
  let agree := bin .add i j
  let path := append (repeatZero i) (both (num (offset (some d))) (repeatZero j))
  bind row.outer (bind row.outer.outer
    (test agree levels.outer.outer.outer (array [path]) (num 0)))

def request (n : Nat) (w : List Bool) (r : Rule) := D.pair (input n w) (instr r)

theorem detours_eval (n w r d) : (detours d).run (request n w r) =
    D.seq (D.seq Enc.fin) ((splits n).map (detour n d)) := by
  have h : row.outer.run (request n w r) = D.seq D.num (List.range (n+1)) := row_eval ..
  unfold detours splits
  rw [D.seq_map]
  refine bind_to h ?_
  intro i hi
  refine bind_to (a:=D.num) (by rw [run_outer,h]) ?_
  intro j hj
  have e : levels.outer.outer.outer.run
      (.pair (.pair (request n w r) (.num i)) (.num j)) = .num n := levels_eval ..
  have b : n ≤ (D.pair (.pair (request n w r) (.num i)) (.num j)).mass := by
    have := input_size n w
    simp only [request,D.mass]; omega
  rw [run_test,e,run_bin,run_outer,run_current,run_current,Op.run,D.fst,D.snd,D.number,D.number]
  by_cases g : i+j=n
  · rw [if_pos (congrArg D.num g),if_pos g]
    refine pair_congr (app_eval (repeat_eval (i:=i) rfl (by omega))
      (pair_congr (by cases d <;> rfl) (repeat_eval (i:=j) rfl (by omega)))) rfl
  · rw [if_neg (show D.num (i+j) ≠ .num n by exact fun h => g (D.num.inj h)),if_neg g]
    rfl

def allPaths (l : Level) :=
  let k := current.left
  let far := match l with
    | .single => repeatZero levels.outer
    | .double => array [selectIndex levels.outer none]
  let turns d := match l with
    | .single => detours d
    | .double => array [array [selectIndex (plus levels.outer 1) (some d)]]
  tests k 0 (array [num 0]) <| tests k 1 (array [far]) <|
    tests k 2 (turns false) (turns true)

theorem all_eval (l n w r) :
    (allPaths l).run (request n w r) = D.seq (D.seq Enc.fin) (paths l n r.kind) := by
  have k : levels.outer.run (request n w r) = .num n := levels_eval ..
  have q : current.left.run (request n w r) = route r.kind := rfl
  have e := detours_eval n w r
  have z := repeat_eval (n:=n) k (by
    have := input_size n w
    rw [request,D.mass]; omega)
  have p := index_eval (i:=(last n).castSucc) k none
  have t (d) := index_eval (i:=(last n).succ) (plus_eval k 1) (some d)
  rcases h : r.kind with _|_|(_|_) <;> rw [h] at q <;> cases l <;>
    simp only [allPaths,run_tests,q,route,D.num.injEq,↓reduceIte,run_array_cons,
      run_array_nil,paths,e,z,p,t] <;> rfl

def subList (l : Level) :=
  map (allPaths l) (both current.right.left.outer (nest current current.right.right.outer))

theorem sub_eval (l n w r) :
    (subList l).run (request n w r) =
      D.seq (Enc.pairOf Enc.bare) (clauses l n r) := by
  refine map_to (all_eval ..) ?_
  intro v _
  simp only [Enc.pairOf,inclusion]
  exact pair_congr (by rw [same]; rfl) (nest_eval rfl (by rw [same]; rfl))

end ModalDL.Grid.Build
