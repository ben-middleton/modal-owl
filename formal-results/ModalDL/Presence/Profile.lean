import ModalDL.Presence.Padding

/-! Relativization preserves the entire role grammar. In particular, the
same automata can be used. Only (inverse) functionality introduces a new
count, on a role already required to be simple. -/
namespace ModalDL.Presence
open DL OWL Roles
variable {s : Sig}

theorem roles (o : Document s) :
    (compile o).laws.flatMap Law.roles = o.laws.flatMap Law.roles := by
  have same (l : Law s) : (lower l).roles = l.roles := by cases l <;> rfl
  simp only [compile,List.flatMap_cons,List.flatMap_map,Function.comp_def,same]
  rfl

private def safe (S : Role s → Prop) (c : Concept s) := ∀ t ∈ c.parts, t.safeAt S

private theorem body_safe (S : Role s → Prop) (c : Concept s) :
    safe S (body c) ↔ safe S c := by
  induction c <;> simp only [body,whenHere,E,safe,Concept.parts,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,List.forall_mem_append,Concept.safeAt,
    true_and] at * <;> simp_all

private theorem guard_safe (S : Role s → Prop) (c : Concept s) :
    safe S (guard c) ↔ safe S c := by
  rw [←body_safe S c]
  simp [guard,E,safe,Concept.parts,Concept.safeAt]

private theorem lower_safe (S : Role s → Prop) (inv : ∀ r, S (Role.inv r) ↔ S r) (l : Law s)
    (ok : l.simple S) (hs : ∀ c ∈ l.roots, safe S c) :
    (lower l).simple S ∧ ∀ c ∈ (lower l).roots, safe S c := by
  have top : safe S E := by simp [safe,E,Concept.parts,Concept.safeAt]
  have imp (c : Concept s) : safe S (whenHere (guard c)) ↔ safe S c := by
    rw [←guard_safe S c]
    simp only [safe,whenHere,E,Concept.parts,List.forall_mem_append,List.forall_mem_cons,
      Concept.safeAt,List.not_mem_nil,false_implies,implies_true,and_true,true_and]
  have only (r : Role s) (c : Concept s) :
      safe S (.only r (whenHere (guard c))) ↔ safe S c := by
    simpa [safe,Concept.parts,Concept.safeAt] using imp c
  have someR (r : Role s) : safe S (.both E (.some r E)) := by
    simp [safe,E,Concept.parts,Concept.safeAt]
  have card (r : Role s) : safe S (.card .maximum 1 r E) ↔ S r := by
    simp [safe,E,Concept.parts,Concept.safeAt]
  cases l <;> simp [Law.simple,Law.roots,lower,Key.map,only,imp,top,someR,card,inv,guard_safe] at ok hs ⊢
  all_goals assumption

theorem profile {o : Document s} {q : Ask s} (h : admissible o (q.roots o)) :
    admissible (compile o) ((question q).roots (compile o)) := by
  obtain ⟨S,g⟩ := h
  have orig : ∀ c ∈ q.roots o, safe S c := by
    intro c hc t ht
    exact g.terms t (List.mem_flatMap.mpr ⟨c,hc,ht⟩)
  simp only [Ask.roots,Document.roots,List.forall_mem_append,List.forall_mem_flatMap] at orig
  have laws := fun l hl => lower_safe S g.simple.inverse l (g.roles l hl) (orig.1.1 l hl)
  refine ⟨S,?_,?_,?_⟩
  · rw [roles]; exact g.toBase
  · simp only [compile,List.forall_mem_cons,List.forall_mem_map]
    exact ⟨trivial,fun l hl => (laws l hl).1⟩
  · change ∀ t ∈ List.flatMap Concept.parts _, t.safeAt S
    rw [List.forall_mem_flatMap]
    change ∀ c ∈ (question q).roots (compile o), safe S c
    simp only [Ask.roots,Document.roots,compile,List.flatMap_cons,List.flatMap_append,
      List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
    refine ⟨⟨⟨?_,fun l hl => (laws l hl).2⟩,?_,?_⟩,?_⟩
    · simp [Law.roots,safe,Concept.parts,Concept.safeAt,E]
    · simp [Fact.roots,safe,Concept.parts,Concept.safeAt,E]
    · intro a ha
      have ha' := orig.1.2 a ha
      cases a <;> simp [actual,Fact.roots,guard_safe] at ha' ⊢ <;> exact ha'
    · have hq := orig.2
      cases q <;> simp [question,Ask.operands,guard_safe] at hq ⊢ <;> exact hq

end ModalDL.Presence
