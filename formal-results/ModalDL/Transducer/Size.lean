import ModalDL.Transducer.IO

namespace ModalDL.Transducer
open Stack Time DL

theorem width {A} [Finite A] (a : A) : (number a).mass ≤ 2+(Finite.all A).length := by
  classical
  have l : Finite.number a < (Finite.all A).length := List.idxOf_lt_length (Finite.mem a)
  rw [number,D.mass]
  have := Nat.log2_le_self (Finite.number a+1)
  omega

namespace Device
variable (m : Device)

theorem growth (z : m.Config) (i : m.I) :
    ((m.advance z).2 i).length ≤ (z.2 i).length+1 := by
  cases e : m.call (m.view z) with
  | none => rw [advance,e]; exact Nat.le_succ _
  | some a =>
    simp only [advance,e]
    cases a.2 i <;> simp [Edit.run] <;> omega

theorem tape_length (x : D) (n : Nat) (i : m.I) :
    ((m.run (m.initial x) n).2 i).length ≤ 4*x.mass+n := by
  induction n with
  | zero =>
    simp only [run,initial]
    split <;> simp [x.word_size]
  | succ n ih =>
    rw [run]
    exact Nat.le_trans (m.growth _ _) (Nat.succ_le_succ ih)

noncomputable def space (n : Nat) :=
  1+(2+(Finite.all m.Q).length)+(1+(Finite.all m.I).length+
    (Finite.all m.I).length*(1+n+n*(2+(Finite.all m.Γ).length)))

theorem space_poly : Polynomial m.space :=
  .add (.const _) (.add (.const _) (.mul (.const _)
    (.add (.add (.const _) .var) (.mul .var (.const _)))))

theorem code_size (x : D) (n : Nat) :
    (m.code (m.run (m.initial x) n)).mass ≤ m.space (4*x.mass+n) := by
  rw [code,D.mass]
  refine Nat.add_le_add (Nat.add_le_add_left (width _) 1) (D.seq_bound _ (Nat.le_refl _) ?_)
  intro i _
  exact D.seq_bound number (m.tape_length x n i) (fun a _ => width a)

end Device
end ModalDL.Transducer
