import ModalDL.Circuit.Stacks

namespace ModalDL.Circuit
open Stack Controller Time

theorem duplicate (x a b c) : dup.Run (pack x a,b,c) (6*x.length+7)
    (pack x (pack x a),b,c) := by
  have l (b c : Tape) : (loop active dupStep).Run (pack x a,b,c) (2*x.length+1)
      (none::a,bits x.reverse b,bits x.reverse c) := by
    induction x generalizing b c with
    | nil => exact stop _ rfl
    | cons i x ih =>
      simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons]
      rw [show 2*(x.length+1)+1=1+(2*x.length+1)+1 by omega]
      exact again rfl (act _ _) (ih (some i::b) (some i::c))
  have k := back_run x.reverse (none::a) b (pack x.reverse c)
  have g := more_run x.reverse (none::pack x a) b c
  rw [List.reverse_reverse,List.length_reverse] at k g
  rw [show 6*x.length+7=1+(2*x.length+1+(2*x.length+2+(1+(2*x.length+2)))) by omega]
  exact (change_run ..).thenDo ((l (none::b) (none::c)).thenDo
    (k.thenDo ((push_run ..).thenDo g)))

def pair (x y : Word) := D.wire x ++ y
@[simp] theorem pair_length (x y) : (pair x y).length=2*x.length+1+y.length := by
  simp [pair]

def wireBack := seq (loop saved (seq backStep (push (some true)))) unhold
def prepend := seq (push (some false)) wireBack

theorem prepend_run (x y a b c) :
    prepend.Run (pack y a,pack x.reverse b,c) (3*x.length+3) (pack (pair x y) a,b,c) := by
  have h (z : Word) (w : Tape) :
      (loop saved (seq backStep (push (some true)))).Run (w,pack z b,c) (3*z.length+1)
        (bits ((z.reverse.flatMap fun i => [true,i])) w,none::b,c) := by
    induction z generalizing w with
    | nil => exact stop _ rfl
    | cons i z ih =>
      simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,bits_append,bits_cons,bits_nil,List.length_cons]
      rw [show 3*(z.length+1)+1=1+1+(3*z.length+1)+1 by omega]
      exact again rfl ((act _ _).thenDo (push_run ..)) (ih _)
  have e (l : Word) : D.wire l=(l.flatMap fun i => [true,i])++[false] := by
    induction l <;> simp [D.wire, *]
  have g := h x.reverse (some false :: pack y a)
  rw [List.length_reverse,List.reverse_reverse] at g
  rw [pair,pack_append,e,bits_append,show 3*x.length+3=1+(3*x.length+1+1) by omega]
  exact (push_run ..).thenDo (g.thenDo (change_run ..))

def first := seq hold (seq (loop top (seq pop saveStep)) (seq pop (seq drop (seq (push none) back))))
def second := seq (loop top (seq pop pop)) pop

theorem first_run (x y a b c) : first.Run (pack (pair x y) a,b,c)
    (5*x.length+2*y.length+8) (pack x a,b,c) := by
  have l (x : Word) (b : Tape) : (loop top (seq pop saveStep)).Run
      (pack (pair x y) a,b,c) (3*x.length+1) (some false::pack y a,bits x.reverse b,c) := by
    induction x generalizing b with
    | nil => exact stop _ rfl
    | cons i x ih =>
      simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons]
      rw [show 3*(x.length+1)+1=1+1+(3*x.length+1)+1 by omega]
      exact again rfl ((pop_run ..).thenDo (act _ _)) (ih (some i::b))
  have g := back_run x.reverse (none::a) b c
  rw [List.reverse_reverse,List.length_reverse] at g
  rw [show 5*x.length+2*y.length+8 =
    1+(3*x.length+1+(1+(2*y.length+2+(1+(2*x.length+2))))) by omega]
  exact (change_run ..).thenDo ((l x (none::b)).thenDo
    ((pop_run ..).thenDo ((drop_run y a _ _).thenDo ((push_run ..).thenDo g))))

theorem second_run (x y a b c) : second.Run (pack (pair x y) a,b,c) (3*x.length+2)
    (pack y a,b,c) := by
  have h : (loop top (seq pop pop)).Run (pack (pair x y) a,b,c) (3*x.length+1)
      (some false::pack y a,b,c) := by
    induction x with
    | nil => exact stop _ rfl
    | cons i x ih =>
      rw [List.length_cons,show 3*(x.length+1)+1=1+1+(3*x.length+1)+1 by omega]
      exact again rfl ((pop_run ..).thenDo (pop_run ..)) ih
  exact h.thenDo (pop_run ..)

end ModalDL.Circuit
