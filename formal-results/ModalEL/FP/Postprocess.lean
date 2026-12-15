import ModalEL.FP.Preprocess

/-! Decode one row of the full result. In the prefix code a list element
containing a binary 0 or 1 has five bits, with its value at offset 3.
No assumption about the other rows, or the output length, is needed. -/

namespace ModalEL.FP.Emit
open ModalDL ModalDL.Time ModalDL.Transducer Simulation Log
variable {A : Type}

private theorem front {xs : List A} (ys : List A) {i : Nat} {a : A} (h : xs[i]? = some a) :
    (xs ++ ys)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

private theorem at_bit (P : A → Prop) {xs : List A} {i : Nat} {a : A} (h : xs[i]? = some a) :
    (D.seq (fun x => bit (P x)) xs).word[5*i+3]? = some true ↔ P a := by
  have one : Nat.log2 1 = 0 := Nat.log2_two_pow (n := 0)
  have w0 : (D.num 0).word = [false,true,false,false] := by simp [D.word, D.digits]; rfl
  have w1 : (D.num 1).word = [false,true,true,false] := by simp [D.word, D.digits, one]; rfl
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    rw [D.seq, D.word]
    cases i with
    | zero =>
      have e := Option.some.inj h
      subst x
      by_cases t : P a
      · rw [bit, if_pos t, w1]; exact iff_of_true rfl t
      · rw [bit, if_neg t, w0]; exact iff_of_false (by simp) t
    | succ i =>
      rw [show 5*(i+1)+3 = 5*i+3+5 by omega]
      by_cases t : P x
      · rw [bit, if_pos t, w1]; exact ih h
      · rw [bit, if_neg t, w0]; exact ih h

theorem first_row (B : Batch) {s ids} (e : B.ids = s :: ids)
    {i j} (h : B.ids[i]? = some j) :
    B.matrix.word[5*i+3]? = some true ↔ B.entails s j := by
  apply at_bit (fun p : Nat × Nat => B.entails p.1 p.2) (a := (s,j))
  unfold cross
  conv => lhs; arg 1; rw [e, List.flatMap_cons]
  apply front
  rw [List.getElem?_map, ← e, h]
  rfl

variable (m : Device)

private theorem output_position {xs : List Nat} {i v} (h : xs[i]? = some v) (b : Bool) :
    (xs.flatMap fun k => [Label.out (m := m) k false, .out k true])[2*i+b.toNat]? =
      some (.out v b) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      have := Option.some.inj h
      subst x
      cases b <;> rfl
    | succ i =>
      rw [show 2*(i+1)+b.toNat = 2*i+b.toNat+2 by omega]
      exact ih h

def offset (i : Term) (b : Bool) :=
  Term.const 5 * (Term.const 2 * i + Term.const b.toNat + Term.const 1) + Term.const 3

theorem read_bit (x : Word) (q i : Nat) (hi : i < capacity x.length q) (b : Bool) :
    (task m x q).batch.matrix.word[5*(2*i+b.toNat+1)+3]? = some true ↔
      showBit m (row m (atTime m x q) i) = some b := by
  rw [← entry m x q i hi b]
  refine first_row _ (ids := (outputs m (capacity x.length q) ++
    (states m q ++ cells m q (width x.length q))).map (code m)) rfl ?_
  change ((labels m x.length q).map (code m))[2*i+b.toNat+1]? = _
  rw [List.getElem?_map, labels, outputs, List.getElem?_cons_succ,
    front _ (output_position m (List.getElem?_range hi) b)]
  rfl

def test (i : Term) (yes no : Stream) : Stream := .read true i no yes no

theorem run_test (x y r i yes no) :
    (test i yes no).run x y r =
      if y[Term.eval x.length r i]? = some true then yes.run x y r else no.run x y r := by
  simp only [test, Stream.run, if_true]
  cases y[Term.eval x.length r i]? with
  | none => rfl
  | some b => cases b <;> rfl

def decode :=
  test (offset (.index 0) false) (.fixed [false])
    (test (offset (.index 0) true) (.fixed [true]) (.fixed []))

def post (e : Term) := Stream.loop (cap e) decode

theorem decode_at (x : Word) (q i : Nat) (hi : i < capacity x.length q) :
    decode.run x (task m x q).batch.matrix.word [i] =
      (showBit m (row m (atTime m x q) i)).toList := by
  simp only [decode, run_test, offset, Term.eval_add, Term.eval_mul, eval_here, eval_const]
  simp only [read_bit m x q i hi]
  cases showBit m (row m (atTime m x q) i) with
  | none => rfl
  | some b => cases b <;> rfl

theorem postprocessing {e : Term} {x : Word} {q : Nat} (clock : e.eval x.length [] = q) :
    (post e).print x (task m x q).batch.matrix.word = m.output (atTime m x q) := by
  rw [post, Stream.print, run_loop, eval_cap, clock, ← extract]
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun i h =>
    decode_at m x q i (List.mem_range.mp h))

end ModalEL.FP.Emit
