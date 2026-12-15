import ModalEL.TableauCNF
import ModalEL.ConstantTime
import ModalDL.Time.Batch

/-! A uniform program for each fixed palette. It reads the input bits and
a list of t indices, then prints the CNF of the square of side t+1.
Only the fixed tile tables are program constants. -/

namespace ModalEL.ConstantDomain.Tableau.Print
open ModalDL ModalDL.Finite ModalDL.Stack ModalDL.Time Prog Lowering
noncomputable section
variable {A : Type} [Finite A] {n : Nat}

def input (t : Nat) (w : List Bool) : D := .pair (Enc.directory t) (.seq switch w)
def short := copy.left
def last := op .length short
def inc (x : Prog) := bin .add x (num 1)
def side := inc last
def full := append short (array [last])

variable (t : Nat) (w : List Bool)

private theorem last_eval : last.run (input t w) = .num t := by
  change Op.length.run (D.seq Code.index (List.finRange t)) = _
  rw [seq_len, List.length_finRange]

private theorem side_eval : side.run (input t w) = .num (t+1) := by
  rw [side, inc, run_bin, last_eval]
  rfl

private theorem full_eval :
    full.run (input t w) = .seq Code.index (List.finRange (t+1)) := by
  rw [List.finRange_succ_last]
  refine app_eval ?_ ?_
  · rw [D.seq_map]; rfl
  · rw [run_array_cons, last_eval]; rfl

def tile (a : A) := D.num (number a)
def tiles (ab : A × A) := D.pair (tile ab.1) (tile ab.2)

def variables (A : Type) [Finite A] :=
  listing (bind full (bind full.outer (lit (.seq tile (all A)))))

private theorem variables_eval (A : Type) [Finite A] :
    (variables A).run (input t w) = Enc.directory (count A (t+1)) := by
  let cells := (List.finRange (t+1)).flatMap fun _ =>
    (List.finRange (t+1)).flatMap fun _ => all A
  have e : (bind full (bind full.outer (lit (.seq tile (all A))))).run (input t w) =
      D.seq tile cells := by
    refine bind_to (full_eval t w) ?_
    intro i _
    exact bind_to (a := Code.index) (by rw [run_outer, full_eval]) (fun _ _ => rfl)
  apply list_range
  simp only [e, D.list_seq, List.length_map, cells, count, List.length_flatMap,
    List.map_const', List.length_finRange, List.sum_replicate_nat]
  ac_rfl

def signed (A : Type) [Finite A] (N i j a : Prog) (b : Bool) :=
  let cell := bin .add i (bin .mul N j)
  both (bin .add a (bin .mul (num (all A).length) cell)) (num b.toNat)

def covers (A : Type) [Finite A] :=
  bind full (map full.outer (map (lit (.seq tile (all A)))
    (signed A side.outer.outer.outer current.outer.outer current.outer current true)))

private theorem covers_eval (A : Type) [Finite A] :
    (covers A).run (input t w) = .seq (D.seq Code.literal)
      ((List.finRange (t+1)).flatMap fun i => (List.finRange (t+1)).map (cover A i)) := by
  refine bind_to (full_eval t w) ?_
  intro i _
  refine map_to (a := Code.index) (by rw [run_outer, full_eval]) ?_
  intro j _
  refine map_to (a := tile) rfl ?_
  intro a _
  simp only [signed, run_both, run_bin, run_outer, side_eval]
  rfl

def edges (R : A → A → Prop) (i j k l : Prog) :=
  map (lit (.seq tiles (bad (fun ab : A × A => R ab.1 ab.2))))
    (array [signed A side.outer.outer.outer i.outer j.outer current.left false,
      signed A side.outer.outer.outer k.outer l.outer current.right false])

def across (P : Palette A) :=
  bind short (bind full.outer (edges P.walk current.outer current (inc current.outer) current))
def down (P : Palette A) :=
  bind full (bind short.outer (edges P.step current.outer current current.outer (inc current)))

private theorem edges_eval (R : A → A → Prop) {x y : D} {i j k l : Prog}
    {a b c d : Fin (t+1)}
    (hi : i.run (.pair (.pair (input t w) x) y) = Code.index a)
    (hj : j.run (.pair (.pair (input t w) x) y) = Code.index b)
    (hk : k.run (.pair (.pair (input t w) x) y) = Code.index c)
    (hl : l.run (.pair (.pair (input t w) x) y) = Code.index d) :
    (edges R i j k l).run (.pair (.pair (input t w) x) y) =
      D.seq (D.seq Code.literal) (edge R a b c d) := by
  refine map_to (a := tiles) rfl ?_
  intro ab _
  simp only [run_array_cons, signed, run_both, run_bin, run_outer, side_eval, hi, hj, hk, hl]
  rfl

def omitTiles (R : A → Prop) := lit (.seq tile (bad R))
def borders (A : Type) [Finite A] (table i j : Prog) :=
  map table (array [signed A side.outer.outer i.outer j.outer current false])

private theorem borders_eval {x : D} {table i j : Prog} {a b : Fin (t+1)} {R : A → Prop}
    (e : table.run (.pair (input t w) x) = D.seq tile (bad R))
    (hi : i.run (.pair (input t w) x) = Code.index a)
    (hj : j.run (.pair (input t w) x) = Code.index b) :
    (borders A table i j).run (.pair (input t w) x) =
      D.seq (D.seq Code.literal) (border R a b) := by
  refine map_to e ?_
  intro a _
  simp only [run_array_cons, signed, run_both, run_bin, run_outer, side_eval, hi, hj]
  rfl

variable (P : Palette A)

def initial (P : Palette A) :=
  let bits := copy.left.right
  tests (bin .le (op .length bits) current) 1 (omitTiles (P.load none))
    (tests (bin .get current bits) 1 (omitTiles (P.load (some true)))
      (omitTiles (P.load (some false))))

private theorem initial_eval (i : Fin (t+1)) :
    (initial P).run (.pair (input t w) (Code.index i)) =
      D.seq tile (bad (P.load w[i.val]?)) := by
  simp only [initial, run_tests, run_bin, run_op, run_left, run_right, run_current,
    run_copy, input, D.fst, D.snd, Op.run, D.list_seq, List.length_map, D.number,
    Code.index, List.getElem?_map, omitTiles, run_lit]
  by_cases h : w.length ≤ i.val
  · simp [h, List.getElem?_eq_none h]
  · have hi : i.val < w.length := by omega
    cases e : w[i.val] <;> simp [h, List.getElem?_eq_getElem hi, e, switch]

def rules (P : Palette A) :=
  let top := bind full (borders A (initial P) current (num 0))
  let west := bind full (borders A (omitTiles P.west) (num 0) current)
  let endRow := bind full (borders A (omitTiles P.endRow) current last.outer)
  append (append (append (append (append (covers A) (across P)) (down P)) top) west) endRow

theorem rules_eval :
    (rules P).run (input t w) = D.seq (D.seq Code.literal) (clauses P w t) := by
  unfold rules clauses
  refine app_eval (app_eval (app_eval (app_eval (app_eval (covers_eval t w A) ?_) ?_) ?_) ?_) ?_
  · refine bind_to (a := Code.index) rfl ?_
    intro i _
    refine bind_to (a := Code.index) (by rw [run_outer, full_eval]) ?_
    exact fun j _ => edges_eval t w P.walk rfl rfl rfl rfl
  · refine bind_to (full_eval t w) ?_
    intro i _
    refine bind_to (a := Code.index) rfl ?_
    exact fun j _ => edges_eval t w P.step rfl rfl rfl rfl
  · refine bind_to (full_eval t w) ?_
    exact fun i _ => borders_eval t w (initial_eval t w P i) rfl rfl
  · refine bind_to (full_eval t w) ?_
    exact fun j _ => borders_eval t w rfl rfl rfl
  · refine bind_to (full_eval t w) ?_
    intro i _
    exact borders_eval t w rfl rfl (by rw [run_outer, last_eval]; rfl)

/-- The program numbers clauses after concatenating the six lists. -/
def numbered (xs : Prog) :=
  save xs (map (listing current) (both current (bin .get current current.outer)))

private theorem numbered_eval {x : D} {xs : Prog} {cs : List (List (Lit n))}
    (e : xs.run x = D.seq (D.seq Code.literal) cs) :
    (numbered xs).run x = D.seq (Code.row (pack cs)) (List.finRange cs.length) := by
  rw [numbered, run_save, e]
  refine map_eval _ _ _ Code.index _ _ (listing_eval cs (D.seq Code.literal) rfl) ?_
  intro j _
  rw [run_both, Code.row, get_pack]
  exact congrArg (D.pair (Code.index j)) (seq_get _ cs j)

def program (P : Palette A) := both (variables A) (numbered (rules P))

theorem program_eval :
    (program P).run (input t w) = Code.cnf (pack (clauses P w t)) := by
  rw [program, run_both, variables_eval, numbered_eval (rules_eval t w P)]
  rfl

end
end ModalEL.ConstantDomain.Tableau.Print
