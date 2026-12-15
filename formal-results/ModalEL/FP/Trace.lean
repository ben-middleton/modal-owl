import ModalEL.FP.Horn

/-! Local propagation for every fixed deterministic stack device. Column
zero is a left boundary. Columns i+1 hold the symbols at depth i on all
stacks, including an explicit value for an empty position. -/

namespace ModalEL.FP.Simulation
open ModalDL ModalDL.Transducer
variable (m : Device)

abbrev Row := m.I → Option m.Γ
abbrev Window := Option (Row m) × Row m × Row m

def row (z : m.Config) (i : Nat) : Row m := fun k => (z.2 k)[i]?
def column (z : m.Config) : Nat → Option (Row m)
  | 0 => none
  | i+1 => some (row m z i)

noncomputable def initial (b : Option Bool) : Row m := by
  classical
  exact fun k => if k = m.data then b.map m.symbol else none

def next (v : m.View) :=
  match m.call v with
  | none => v.1
  | some (q, _) => q

def update (v : m.View) (a : Window m) : Row m := fun k =>
  match m.call v with
  | none => a.2.1 k
  | some (_, acts) =>
    match acts k with
    | .keep => a.2.1 k
    | .pop => a.2.2 k
    | .push b => match a.1 with
      | none => some b
      | some left => left k

def showBit (a : Row m) := (a m.data).bind m.display
def view (z : m.Config) : m.View := (z.1, row m z 0)
def window (z : m.Config) (i : Nat) : Window m :=
  (column m z i, row m z i, row m z (i+1))

private theorem view_eq (z : m.Config) : view m z = m.view z := by
  refine Prod.ext rfl ?_
  funext k
  change (z.2 k)[0]? = (z.2 k).head?
  cases z.2 k <;> rfl

theorem next_ok (z : m.Config) : next m (view m z) = (m.advance z).1 := by
  rw [view_eq, next, Device.advance]
  cases m.call (m.view z) <;> rfl

theorem update_ok (z : m.Config) (i) :
    update m (view m z) (window m z i) = row m (m.advance z) i := by
  rw [view_eq]
  funext k
  simp only [update, window, row, Device.advance]
  cases m.call (m.view z) with
  | none => rfl
  | some p =>
    dsimp only
    cases p.2 k with
    | keep => rfl
    | pop => simp [Stack.Edit.run, List.getElem?_tail]
    | push b => cases i <;> rfl

noncomputable def atTime (w : Word) := m.run (Stack.Binary.start m w)

theorem load (w : Word) (i) : row m (atTime m w 0) i = initial m w[i]? := by
  funext k
  by_cases e : k = m.data <;> simp [row, atTime, Device.run, Stack.Binary.start, initial, e]

theorem height (w : Word) (t) :
    ((atTime m w t).2 m.data).length ≤ w.length + t := by
  induction t with
  | zero => simp [atTime, Device.run, Stack.Binary.start]
  | succ t ih =>
    change ((m.advance (atTime m w t)).2 m.data).length ≤ _
    rw [Device.advance]
    cases m.call (m.view (atTime m w t)) with
    | none => exact Nat.le_succ_of_le ih
    | some p =>
      change ((p.2 m.data).run _).length ≤ _
      cases p.2 m.data <;> simp only [Stack.Edit.run, List.length_tail, List.length_cons] <;>
        omega

/-- Scan enough positions to cover the entire data stack. Auxiliary
symbols and padding positions contribute the empty string. -/
private theorem scan (l : List m.Γ) (n : Nat) (h : l.length ≤ n) :
    ((List.range n).flatMap fun i => (l[i]?.bind m.display).toList) =
      l.flatMap (fun a => (m.display a).toList) := by
  induction n generalizing l with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [this]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.flatMap_cons]
      exact congrArg ((m.display a).toList ++ ·) (ih l (Nat.le_of_succ_le_succ h))

def capacity (n t : Nat) := n + t + 1
def width (n t : Nat) := capacity n t + t

theorem extract (w : Word) (t) :
    ((List.range (capacity w.length t)).flatMap fun i =>
        (showBit m (row m (atTime m w t) i)).toList) = m.output (atTime m w t) :=
  scan m _ _ (Nat.le_succ_of_le (height m w t))

end ModalEL.FP.Simulation
