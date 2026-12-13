import ModalDL.Demand.Correct

/-! Both support algorithms call the ordinary solver only within
the regular profile and retain the original role hierarchy. -/
namespace ModalDL.LocalProfile
open DL Roles Query
variable {s : Sig} {m : Nat} {S : Role s → Prop} {t : Flat s m}

theorem polarity (b) (c : Plain s m) (g : safe S c) :
    safe S (c.polarity b) := by cases b <;> exact g

theorem all (xs : List (Plain s m)) :
    safe S (Term.allOf xs) ↔ ∀ c ∈ xs, safe S c := by
  induction xs <;> simp [Term.allOf,safe, *]

theorem any (xs : List (Plain s m)) :
    safe S (Term.anyOf xs) ↔ ∀ c ∈ xs, safe S c := by
  induction xs <;> simp [Term.anyOf,Term.disj,Term.bot,safe, *]

@[simp] theorem pattern_safe (b : Bits m) : safe S (pattern (s:=s) b) := by
  simp only [pattern,all,List.forall_mem_map]
  exact fun _ _ => polarity _ _ trivial

@[simp] theorem named_safe : safe S (named s m) := by
  simp [named,any,person,safe]

theorem some_safe (xs : List (Bits m)) :
    safe S (.anyOf (xs.map pattern)) := by simp [any]

def Extra (S : Role s → Prop) (xs : List (Plain s m × Plain s m)) :=
  ∀ z ∈ xs, safe S z.1 ∧ safe S z.2

theorem extend (h : Suitable t S)
    {xs : List (Plain s m × Plain s m)} {a b : List (Plain s m)}
    (r : Extra S xs) (u : ∀ c ∈ a, safe S c) (v : ∀ c ∈ b, safe S c) :
    Profile {t.task with sub:=t.task.sub ++ xs,here:=a,there:=b} := by
  refine ⟨S,h.toBase,?_⟩
  have z := h.roots
  simp only [Task.roots,List.forall_mem_append,List.map_append,List.forall_mem_map] at z ⊢
  exact ⟨⟨⟨u,v⟩,⟨⟨z.1.2.1,fun c hc => (r c hc).1⟩,⟨z.1.2.2,fun c hc => (r c hc).2⟩⟩⟩,z.2⟩

theorem standard (h : Suitable t S) (g : Diagram s.names m) (q : Need s.names m) :
    Profile (localTest t g q) := by
  apply extend h
  · simp only [Extra,guards,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
      List.forall_mem_flatMap,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨⟨⟨trivial,named_safe,some_safe _⟩,fun i _ => ⟨h.body i,trivial⟩⟩,
      fun _ _ => ⟨trivial,pattern_safe _⟩⟩,fun _ _ _ _ => ⟨trivial,polarity _ _ trivial⟩⟩
  · cases q with
    | point => exact fun c hc => h.roots c (t.task.here_mem hc)
    | goal => exact fun c hc => h.roots c (t.task.there_mem hc)
    | named a i => simp [obligation,safe,person,h.body]
    | other b i => simp [obligation,safe,h.body]
  · simp
end ModalDL.LocalProfile

namespace ModalDL.Demand.Terms
open DL Roles LocalProfile
variable {s : Sig} {m : Nat} {S : Role s → Prop} {t : Flat s m}

@[simp] theorem available_safe (v : View s m) : safe S (available v) := by
  unfold available
  split
  · exact named_safe
  · trivial

@[simp] theorem permit_safe (h : Suitable t S) (used) : safe S (permit t used) := by
  refine ⟨some_safe _,?_⟩
  simp only [safe,LocalProfile.all,List.forall_mem_map]
  exact fun i _ => ⟨trivial,h.body i⟩

theorem profile (h : Suitable t S) (v : View s m) (pool used : Types m) (q z) :
    Profile (query t v pool used q z) := by
  apply extend h
  · simp only [Extra,guards,List.forall_mem_append,List.forall_mem_map]
    refine ⟨⟨⟨?_,fun i _ => ⟨h.body i,trivial⟩⟩,fun b _ =>
      ⟨available_safe v,pattern_safe b⟩⟩,?_⟩
    · rintro ⟨c,b⟩ _
      cases c <;> exact ⟨trivial,polarity _ _ trivial⟩
    · cases z <;> simp [filter,permit_safe h]
  · cases q with
    | point => exact fun c hc => h.roots c (t.task.here_mem hc)
    | goal => exact fun c hc => h.roots c (t.task.there_mem hc)
    | named a i => simp [obligation,safe,Query.person,h.body]
    | other b i => simp [obligation,safe,h.body]
  · cases z <;> simp only [seek,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    refine ⟨available_safe _,permit_safe h _,?_⟩
    simp only [fragment,LocalProfile.all,List.forall_mem_map]
    exact fun _ _ => polarity _ _ trivial

end ModalDL.Demand.Terms
