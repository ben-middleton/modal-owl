import ModalDL.Graph.Realize

namespace ModalDL.Graph
open DL Balance
variable {C E X : Type} {v : X → Star C E} {one : C → Prop} {m : Nat} {r : Reverse E}

theorem requests_empty {s : Star C E} {c} (h : ¬s.asks c) : s.requests c=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i e
  exact h ⟨i,((s.member _ _).mp e).2⟩

theorem one_iff {p : X → Prop} {x} (s : p x) : size p=.few 1 ↔ ∀ y, p y → x=y := by
  constructor
  · intro h
    have k : ¬Count 2 p := fun e => by
      have l : 2≤1 := (available h 2).mp e
      omega
    have u : Count 1 (fun y => x=y) := (one_count _).mpr ⟨x,rfl⟩
    exact saturated k u (fun y e => e ▸ s)
  · intro h
    have a : Lists [x] p := by
      refine ⟨by simp,fun y => ?_⟩
      rw [List.mem_singleton]
      exact ⟨fun k => k.symm ▸ s,fun k => (h y k).symm⟩
    exact a.size_eq

structure Checked (s : Sheet (Star C E)) (one : C → Prop) (m : Nat) (r : Reverse E) : Prop where
  valid : ∀ z ∈ s, z.1.Valid one m
  single : ∀ z ∈ s, one z.1.src → Sheet.value (fun a => a.src=z.1.src) s = .few 1
  many : ∀ z ∈ s, ¬one z.1.src → (Sheet.value (fun a => a.src=z.1.src) s).has (quota m)
  occurs : ∀ z ∈ s, ∀ i, (Sheet.value (fun a => a.src=z.1.dest i) s).has 1
  supply : ∀ z ∈ s, ∀ i, one z.1.src →
    let d := z.1.dest i
    (Sheet.value (fun a => a.src=d ∧ ¬a.asks z.1.src) s).has ((z.1.requests d).length)
  balances : ∀ z ∈ s, ∀ i, z.1.shared i →
    let k := z.1.key i
    Sheet.value (fun a => a.sends k) s = Sheet.value (fun a => a.sends (k.rev r)) s

namespace Checked
variable {s : Sheet (Star C E)} (h : Checked s one m r)
include h

theorem balance {k} (g : ∃ x : s.Place, (s.entry x).sends k) :
    size (fun x => (s.entry x).sends k)=size (fun x => (s.entry x).sends (k.rev r)) := by
  obtain ⟨x,i,e,rfl⟩ := g
  obtain ⟨_,z⟩ := s.entry_mem x
  rw [Sheet.value_eq (fun z : Star C E => z.sends ((s.entry x).key i)) s,
    Sheet.value_eq (fun z : Star C E => z.sends (((s.entry x).key i).rev r)) s]
  exact h.balances _ z i e

theorem conditions : Conditions s.entry one m r := by
  constructor
  · intro x
    obtain ⟨_,z⟩ := s.entry_mem x
    exact h.valid _ z
  · intro x y u e
    obtain ⟨_,z⟩ := s.entry_mem x
    have g := h.single _ z u
    rw [← Sheet.value_eq] at g
    exact (one_iff (p:=fun i => (s.entry i).src=(s.entry x).src) (x:=x) rfl).mp g y e.symm
  · intro x u
    obtain ⟨_,z⟩ := s.entry_mem x
    have g := h.many _ z u
    rw [← Sheet.value_eq,size_spec] at g
    exact g
  · intro x i
    obtain ⟨_,z⟩ := s.entry_mem x
    have g := h.occurs _ z i
    rw [← Sheet.value_eq,size_spec,one_count] at g
    exact g
  · intro x d k
    by_cases a : (s.entry x).asks d
    · obtain ⟨i,rfl⟩ := a
      obtain ⟨_,z⟩ := s.entry_mem x
      have g := h.supply _ z i k
      dsimp only at g
      rw [← Sheet.value_eq,size_spec] at g
      exact g
    rw [requests_empty a,List.length_nil]
    exact zero_count _
  · intro k
    by_cases a : ∃ x, (s.entry x).sends k
    · exact h.balance a
    by_cases b : ∃ x, (s.entry x).sends (k.rev r)
    · have e := h.balance b
      rw [Key.twice] at e
      exact e.symm
    exact ((zero_iff _).mpr (not_exists.mp a)).trans ((zero_iff _).mpr (not_exists.mp b)).symm

noncomputable def wiring : Wiring s.entry r := h.conditions.realize s.numbered

end Checked
end ModalDL.Graph
