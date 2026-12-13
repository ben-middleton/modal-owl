import ModalDL.Time.Bank

/-! Automata for hierarchies without proper role chains. From a role
state a unit production is one epsilon step, reflexivity is an epsilon
step to the accepting state, and a terminal reads the current role.
This includes cycles of unit productions and both orientations. -/
namespace ModalDL.Short
open DL Roles Time
variable {s : Sig}
abbrev State (s : Sig) := Option (Role s)
abbrev Edge (s : Sig) := Arc (State s) (Role s)

def Short (rs : List (RoleLaw s)) := ∀ a w, source rs a w → w.length≤1

def stop (r : Role s) : Edge s := ⟨some r,some r,none⟩
def hop (r : Role s) (q : State s) : Edge s := ⟨some r,none,q⟩
def orientations (r : Role s) (a : State s) : List (Edge s) :=
  [hop r a,hop r.inv (a.map Role.inv)]

def edges : RoleLaw s → List (Edge s)
  | .incl [] r => if r=.top then [] else orientations r none
  | .incl [a] r => if r=.top then [] else orientations r (some a)
  | _ => []

def arcs (rs : List (RoleLaw s)) := (originals s).map stop ++ rs.flatMap edges

def machine (rs : List (RoleLaw s)) (r : Role s) : NFA (Role s) where
  Q := State s
  start := some r
  final := [none]
  arcs := arcs rs

def name : State s → D := Enc.symbol Enc.role

def bank (rs : List (RoleLaw s)) : Bank (Role s) where
  machine := machine rs
  name _ := name
  inj := by
    intro a q r e
    change State s at q r
    change name q=name r at e
    cases q <;> cases r <;> simp [name,Enc.symbol,D.tag] at * <;> exact congrArg some e

theorem hop_iff (r : Role s) (a q : State s) (b) :
    hop b q ∈ orientations r a ↔ Orient Role.inv a.toList r b q.toList := by
  cases a <;> cases q <;> simp [orientations,hop,Orient,backwards]

theorem edge_iff (l : RoleLaw s) (q : State s) (b) :
    hop b q ∈ edges l ↔ fromLaw l b q.toList := by
  cases l with
  | apart => simp [edges,fromLaw]
  | incl w r =>
    rcases w with _|⟨a,_|⟨z,v⟩⟩
    · cases r <;> simp [edges,fromLaw,hop_iff]
    · cases r <;> simp [edges,fromLaw,hop_iff]
    · have small : q.toList.length≤1 := by cases q <;> simp
      have f : q.toList≠a::z::v := fun h => by rw [h] at small; simp at small
      have g : q.toList≠backwards Role.inv (a::z::v) :=
        fun h => by rw [h] at small; simp [backwards] at small
      cases r <;> simp [edges,fromLaw,Orient,f,g]

theorem use_hop {a : Role s} {q : State s} {rs} (h : source rs a q.toList) :
    hop a q ∈ arcs rs := by
  obtain ⟨l,k,e⟩ := h
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,k,(edge_iff ..).mpr e⟩)

theorem cases_arc (rs : List (RoleLaw s)) (e : Edge s) (h : e∈arcs rs) :
    (∃ a, e=stop a) ∨ ∃ a q, e=hop a q ∧ source rs a q.toList := by
  rcases List.mem_append.mp h with m|m
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact .inl ⟨a,rfl⟩
  obtain ⟨l,k,b⟩ := List.mem_flatMap.mp m
  have : ∃ a q, e=hop a q := by
    cases l with
    | apart => contradiction
    | incl w r =>
      rcases w with _|⟨a,_|⟨z,v⟩⟩ <;> simp only [edges] at b
      all_goals try split at b
      all_goals try contradiction
      all_goals
        simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at b
        rcases b with rfl|rfl <;> exact ⟨_,_,rfl⟩
  obtain ⟨a,q,rfl⟩ := this
  exact .inr ⟨a,q,rfl,l,k,(edge_iff ..).mp b⟩

end ModalDL.Short
