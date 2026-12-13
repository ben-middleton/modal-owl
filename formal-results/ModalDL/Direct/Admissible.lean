import ModalDL.Direct.Questions

namespace ModalDL.Direct.Surface
open DL OWL Roles
variable {s : Sig}

theorem map_pairs {A B : Type} (f : A → B) (xs : List A) :
    pairs (xs.map f) = (pairs xs).map (fun z => (f z.1,f z.2)) := by
  simp only [pairs,List.map_flatMap,Function.comp_def,List.get_eq_getElem,List.getElem_map]
  simp only [apply_ite,List.map_cons,List.map_nil]
  have result (n : Nat) (h : n=xs.length) :
      (List.finRange n).flatMap (fun i => (List.finRange n).flatMap fun j =>
        if i.val < j.val then [(f (xs.get ⟨i.val, h ▸ i.isLt⟩), f (xs.get ⟨j.val, h ▸ j.isLt⟩))] else []) =
      (List.finRange xs.length).flatMap (fun i => (List.finRange xs.length).flatMap fun j =>
        if i.val < j.val then [(f xs[i.val], f xs[j.val])] else []) := by
    subst n
    rfl
  exact result _ (List.length_map (f:=f))

theorem role_laws (a : Law s) : (law a).roles = a.roles.map oldLaw := by
  cases a <;> simp [law,Law.roles,Law.roleEq,map_pairs,oldLaw,old_inv,
    List.flatMap_map,List.map_flatMap,Function.comp_def]

theorem roles (o : Document s) :
    (document o).laws.flatMap Law.roles = equivalence s ++ (o.laws.flatMap Law.roles).map oldLaw := by
  have u : (rules s).flatMap Law.roles = equivalence s := rfl
  simp only [document,List.flatMap_append,u,List.flatMap_map,List.map_flatMap,
    Function.comp_def,role_laws]

theorem safe (S : Role s → Prop) (c : Concept s) :
    (concept c).safeAt (fun r => S (project r)) ↔ c.safeAt S := by
  cases c <;> simp [concept,Concept.safeAt]

theorem simple (S : Role s → Prop) (a : Law s) :
    (law a).simple (fun r => S (project r)) ↔ a.simple S := by
  cases a <;> simp [law,Law.simple]

theorem profile {o : Document s} {q : Ask s} (h : admissible o (q.roots o)) :
    admissible (document o) ((question q).roots (document o)) := by
  obtain ⟨S,g⟩ := h
  refine ⟨fun r => S (project r),?_,?_,?_⟩
  · rw [roles]
    exact base_safe (t:={roles := o.laws.flatMap Law.roles}) g.toBase
  · intro a ha
    rcases List.mem_append.mp ha with p|p
    · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with rfl|rfl|rfl <;> trivial
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp p
      exact (simple _ _).mpr (g.roles b hb)
  · simp only [roots,OWL.pool,List.forall_mem_flatMap,List.forall_mem_map,parts,safe]
    exact fun c hc b hb => g.terms b (List.mem_flatMap.mpr ⟨c,hc,hb⟩)

end ModalDL.Direct.Surface
