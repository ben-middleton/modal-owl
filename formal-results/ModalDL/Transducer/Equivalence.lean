import ModalDL.Transducer.Size
import ModalDL.Stack.Reduce

namespace ModalDL.Transducer
open Time Prog Stack

namespace Device
variable (m : Device)

def update (z : m.Config) (_ : D) := m.advance z

theorem steps (xs : List D) (z : m.Config) : xs.foldl m.update z=m.run z xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,ih,List.length_cons,m.first]; rfl

theorem interpreter (p : Nat → Nat) (h : Polynomial p) :
    ∃ a : Prog, ∀ x, a.run x=m.code (m.run (m.initial x) (p x.mass)) := by
  obtain ⟨clock,len⟩ := Stack.clock h
  have room := m.space_poly.comp ((Polynomial.mul (.const 4) .var).add h)
  obtain ⟨extra,capacity⟩ := Stack.clock ((Polynomial.add (.const 1) clock.poly).add room)
  let step := after m.move copy.right
  let ticks := map clock current
  refine ⟨scan ticks m.start extra step,?_⟩
  intro x
  rw [← len,← steps]
  have e : ticks.run x=.seq id (clock.run x).list := rfl
  have s (z : m.Config) (i : D) : step.run (.pair i (m.code z))=m.code (m.update z i) :=
    m.move_eval z
  apply scan_eval (enc:=m.code) (op:=m.update) e (m.start_eval x) s
  intro ys zs v
  rw [D.mass,steps]
  have k := Nat.le_trans (clock.run x).normalize (clock.bounded x).1
  rw [v] at k
  have r := len x
  rw [v,List.length_append] at r
  have := D.seq_append id ys zs
  have := (D.seq id ys).pos
  have l := Nat.le_trans (m.code_size x ys.length)
    (m.space_poly.mono (show 4*x.mass+ys.length ≤ 4*x.mass+p x.mass by omega))
  have t := (extra.run x).length_le
  rw [capacity] at t
  simp only [id_eq] at t
  omega

end Device

theorem simulate {f : D → D} (g : PolyTime f) : byProgram f := by
  obtain ⟨m,p,h,l⟩ := g
  obtain ⟨a,e⟩ := m.interpreter p h
  refine ⟨after m.write a,fun x => ?_⟩
  rw [run_after,e]
  exact m.write_eval _ _ (l x).2

/-- On total tree functions the fixed program language captures
polynomial time on deterministic finite-stack machines. -/
theorem equivalent (f : D → D) : byProgram f ↔ PolyTime f :=
  ⟨implement,simulate⟩

end ModalDL.Transducer
