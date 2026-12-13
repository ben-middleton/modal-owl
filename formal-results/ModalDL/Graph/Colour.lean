import ModalDL.Graph.Maximal

namespace ModalDL.Graph
open DL Balance Classical

namespace Colour
open Maximal
variable {X : Type} {n : Nat} (near : X → List X)

def safe (u v : X × Fin (n+1)) :=
  (u.1=v.1 → u.2=v.2) ∧ (u.1≠v.1 → v.1 ∈ near u.1 → u.1 ∈ near v.1 → u.2≠v.2)

def proper (s : Set (X × Fin (n+1))) := ∀ u v, s u → s v → safe near u v

theorem symmetric {u v : X × Fin (n+1)} (k : safe near u v) : safe near v u :=
  ⟨fun e => (k.1 e.symm).symm,fun h p q => Ne.symm (k.2 (Ne.symm h) q p)⟩

theorem maximal :
    ∃ s : Set (X × Fin (n+1)), proper near s ∧
      ∀ t, proper near t → below s t → below t s := by
  apply exists_maximal (proper near) (fun _ _ h => h.elim)
  rintro c h p u v ⟨a,e,s⟩ ⟨b,g,t⟩
  exact (h a b e g).elim (fun k => p b g _ _ (k _ s) t) (fun k => p a e _ _ s (k _ t))

theorem fresh {s : Set (X × Fin (n+1))} (g : proper near s)
    (x) (l : (near x).length ≤ n) : ∃ k, ∀ y ∈ near x, ¬s (y,k) := by
  apply Classical.byContradiction
  intro h
  have e (i : Fin (n+1)) : ∃ y ∈ near x, s (y,i) := by
    apply Classical.byContradiction
    intro u
    exact h ⟨i,fun y b t => u ⟨y,b,t⟩⟩
  have p := card (fun i => (e i).choose) (near x) (fun i => (e i).choose_spec.1)
    (fun i j a => (g _ _ (e i).choose_spec.2 (e j).choose_spec.2).1 a)
  omega

theorem exists_colour (l : ∀ x, (near x).length ≤ n) :
    ∃ c : X → Fin (n+1), ∀ x y, x≠y → y ∈ near x → x ∈ near y → c x≠c y := by
  obtain ⟨s,g,k⟩ := maximal (n:=n) near
  have all (x) : ∃ i, s (x,i) := by
    apply Classical.byContradiction
    intro b
    obtain ⟨i,f⟩ := fresh near g x (l x)
    let t (u) := s u ∨ u=(x,i)
    have ok (u) (h : s u) : safe near (x,i) u := by
      rcases u with ⟨y,j⟩
      have ne : x≠y := by rintro rfl; exact b ⟨j,h⟩
      refine ⟨fun z => (ne z).elim,fun _ l _ e => f y l ?_⟩
      change i=j at e
      exact e.symm ▸ h
    have a : proper near t := by
      rintro u v (p|rfl) (q|rfl)
      · exact g _ _ p q
      · exact symmetric near (ok _ p)
      · exact ok _ q
      · exact ⟨fun _ => rfl,fun e => (e rfl).elim⟩
    exact b ⟨i,k t a (fun _ => Or.inl) _ (.inr rfl)⟩
  exact ⟨fun x => (all x).choose,fun x y =>
    (g _ _ (all x).choose_spec (all y).choose_spec).2⟩

end Colour
end ModalDL.Graph
