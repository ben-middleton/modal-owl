import ModalDL.Grid.PathCode

namespace ModalDL.Grid
open Time Code

namespace Build
open Prog Compiler
variable {x : D}

def marker (i : Prog) := leaf 1 (bin .add (num 13) (bin .mul (num 2) i))

theorem marker_eval {p : Prog} {i} (h : p.run x = .num i) :
    (marker p).run x = Enc.bare (compile 0 (.atom (.index i))) := by
  rw [marker,run_leaf,run_bin,run_bin,h]; rfl

def letters := alphabet size
def inputTerm (a : Prog) := tests a 0 (leaf 1 (num 6)) (leaf 1 (num 7))
def transfer (a : Prog) :=
  unary 4 (num 0) (unary 6 (tag 0 (num 1)) (unary 4 (num 0) a))

def position :=
  let b := bin .get current copy.left.right
  let i := marker current
  array [both (num 0) (both i (inputTerm b)),
    both (num 1) (both i (transfer (marker (plus current 1))))]

theorem position_eval (n w) (i : Fin (List.length w)) :
    position.run (.pair (input n w) (Enc.fin i)) =
      D.seq instr (indexRules i.val (w.get i)) := by
  let z := D.pair (input n w) (Enc.fin i)
  have a : current.run z = .num i.val := rfl
  have b : (bin .get current copy.left.right).run z = switch (w.get i) :=
    seq_get switch w i
  have g : (inputTerm (bin .get current copy.left.right)).run z =
      Enc.bare (compile 0 (.atom (.input (w.get i)))) := by
    rw [inputTerm,run_tests,b]
    cases w.get i <;> rfl
  have y := marker_eval (plus_eval a 1)
  refine pair_congr (pair_congr rfl (pair_congr (marker_eval a) g))
    (pair_congr (pair_congr rfl (pair_congr (marker_eval a) ?_)) rfl)
  change (transfer (marker (plus current 1))).run z = _
  simp only [transfer,run_unary,y]; rfl

def instructions (t : Tiles) :=
  let common := lit (.seq instr (shape ++ frame t))
  let a := lit (instr (now .goal (.atom (.index 0))))
  let e := both (num 0) (both (marker size) (leaf 1 (num 5)))
  let z := lit (instr (afterBlock (.atom .blank) false (.atom .blank)))
  append common (append (array [a,e,z]) (bind letters position))

theorem instructions_eval (t n w) :
    (instructions t).run (input n w) = D.seq instr (rules t w) := by
  have e : letters.run (input n w) = .seq Enc.fin (List.finRange w.length) := by
    rw [letters,alphabet_eval (size_eval n w) (by have := input_size n w; omega)]
    exact (Enc.directory_eq _).symm
  unfold instructions rules initial
  refine app_eval rfl (app_eval ?_ (bind_to e (fun i _ => position_eval n w i)))
  exact pair_congr rfl (pair_congr (pair_congr rfl
    (pair_congr (marker_eval (size_eval n w)) rfl)) rfl)

def compiler (t : Tiles) (l : Level) :=
  both signature (both (hierarchyProg l)
    (both (bind (instructions t) (subList l)) (lit (Enc.bare (compile 0 .goal)))))

theorem compiler_eval (t l n w) :
    (compiler t l).run (input n w) = Enc.seed (seed t l n w) := by
  refine pair_congr (signature_eval ..) (pair_congr (hierarchy_eval ..)
    (pair_congr (bind_to (instructions_eval ..) (fun r _ => sub_eval ..)) ?_))
  exact (same n .goal).symm

end Build

def problem (t : Tiles) (l : Level) : Decision where
  Input := Nat × List Bool
  code x := Build.input x.1 x.2
  legal _ := True
  yes x := Nonempty (Tiling t x.2 (side (width l x.1)))

theorem reduction (t l) : (problem t l).Reduces (hardInputs l) :=
  ⟨Build.compiler t l,fun x _ =>
    ⟨seed t l x.1 x.2,legal ..,Build.compiler_eval ..,(correct ..).symm⟩⟩

end ModalDL.Grid
