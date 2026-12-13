import ModalDL.Circuit.Complete
import ModalDL.Stack.Reduce
import ModalDL.Time.Towers

/-! The hardness class used for tiling contains all languages
specified by a polynomial verifier and a tower-bounded certificate.
Both exponential levels use exactly the same simulation. -/
namespace ModalDL.Stack
open Time Decision Circuit

theorem of_member {l : Level} {L : D → Prop} (h : Member l (language L)) :
    Within l L := by
  obtain ⟨v,p,hp,t⟩ := h
  obtain ⟨c,q,hq,g⟩ := driver v
  have a : Polynomial (fun n => 2+n+2*n) :=
    .add (.add (.const 2) .var) (.mul (.const 2) .var)
  obtain ⟨r,hr,b⟩ := l.absorb ((Engine.charge_poly hq).comp a) (Polynomial.var.add hp)
  refine ⟨Engine.machine c,r,hr,?_,?_⟩
  · intro x k u
    obtain ⟨d,y⟩ := Engine.sound g u
    exact (t x trivial).1 d y
  · intro x hx
    obtain ⟨d,m,y⟩ := (t x trivial).2 hx
    change d.mass ≤ l.tower (p x.mass) at m
    have f := Nat.le_trans m (l.mono (Nat.le_add_left (p x.mass) x.mass))
    have e := Nat.le_trans (Nat.le_of_lt (l.dominates x.mass))
      (l.mono (Nat.le_add_right x.mass (p x.mass)))
    exact (Engine.complete (x:=x) g hq d y (by simp only [id_eq]; omega)).mono (b x.mass)

theorem hard (l : Level) : Decision.Hard l (hardInputs l) :=
  fun _ h => reduces (of_member h)

end ModalDL.Stack
