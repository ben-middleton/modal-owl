import ModalDL.Short.Machines

namespace ModalDL.Short
open DL Roles Time
variable {s : Sig} {rs : List (RoleLaw s)} {r : Role s}

theorem sound {q : State s} {w} (g : (machine rs r).Run q w) :
    Derives (source rs) q.toList w := by
  induction g with
  | @done q e =>
    have : q=none := List.mem_singleton.mp e
    rw [this]; exact .nil
  | @move q a u w e _ ih =>
    rcases cases_arc rs _ e with ⟨i,z⟩|⟨i,j,z,v⟩
    · cases z; exact .keep _ ih
    · cases z; exact Language.rule v ih

theorem complete (h : Short rs) {xs w} (g : Derives (source rs) xs w)
    (q : State s) (a : xs=q.toList) : (machine rs r).Run q w := by
  induction g generalizing q with
  | nil => cases q with
    | none => exact .done (List.mem_singleton.mpr rfl)
    | some => contradiction
  | @keep i xs u t _ =>
    cases q with
    | none => contradiction
    | some j =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj a
      cases t
      exact NFA.Run.move (M:=machine rs r) (q:=some i) (w:=[]) (a:=some i) (r:=(none : State s))
        (List.mem_append_left _ (List.mem_map_of_mem (f:=stop) (mem_originals i)))
        (.done (List.mem_singleton.mpr rfl))
  | @use i rule xs v u z _ t ih _ =>
    cases q with
    | none => contradiction
    | some j =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj a
      cases t
      have len := h i rule z
      have : ∃ y : State s, rule=y.toList := by
        rcases rule with _|⟨b,_|l⟩
        · exact ⟨none,rfl⟩
        · exact ⟨some b,rfl⟩
        · simp at len
      obtain ⟨y,rfl⟩ := this
      rw [List.append_nil]
      exact .move (a:=none) (r:=y) (use_hop z) (ih y rfl)

theorem correct (h : Short rs) : (bank rs).correct (source rs) :=
  fun r _ => ⟨fun g => sound (r:=r) (q:=some r) g,fun g => complete h g (some r) rfl⟩

end ModalDL.Short
