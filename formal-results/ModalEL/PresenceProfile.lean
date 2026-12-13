import ModalEL.PresenceBounds

namespace ModalEL.Presence
variable {v : Vocabulary}

private def split (i : Nat) (ks : List (OWLAxiom v)) :=
  ks.flatMap fun k => (Pointed.splitAxiom i k).1

private theorem one_law (tab) (i) (a : OWLAxiom v) (s : Statement v)
    (non : ∀ x y, s ≠ .sub x y) :
    s ∈ split i (translate tab a) ↔ s ∈ a.normalize.flatMap (lower tab) := by
  have core (ss : List (Statement v)) : split i (ss.map OWLAxiom.core) = ss := by
    induction ss with
    | nil => rfl
    | cons x xs ih =>
      change x :: split i (xs.map OWLAxiom.core) = _
      rw [ih]
  cases a <;> first
    | simp only [translate,core]
      done
    | simp [translate,split,Pointed.splitAxiom,OWLAxiom.normalize,forbidAssertion,
        classAssertion,lower,non]
  all_goals first
    | split <;> simp [forbidAssertion,OWLAxiom.normalize,classAssertion,non]
    | constructor
      · rintro ⟨_,_,_,e⟩; exact (non _ _ e.symm).elim
      · rintro ⟨_,⟨_,_,_,rfl⟩,h⟩; simp [non] at h

private theorem kept (o : OWLSource v) (s : Statement v) (non : ∀ x y, s ≠ .sub x y) :
    s ∈ (Pointed.laws (compile o)).axioms ↔
      ∃ a ∈ o.normalize.axioms, s ∈ lower o.normalize.expressions a := by
  let i := Pointed.marker (compile o)
  have extra : s ∉ split i (setup v) := by
    simp [setup,split,Pointed.splitAxiom,OWLAxiom.normalize,non]
  change s ∈ split i (setup v ++ _) ↔ _
  rw [show ∀ xs, split i (setup v ++ xs) = split i (setup v) ++ split i xs from
    fun _ => List.flatMap_append]
  rw [List.mem_append,or_iff_right extra]
  simp only [split,List.mem_flatMap]
  constructor
  · rintro ⟨k,⟨a,ha,hk⟩,hs⟩
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp ((one_law _ i a s non).mp (List.mem_flatMap.mpr ⟨k,hk,hs⟩))
    exact ⟨t,List.mem_flatMap.mpr ⟨a,ha,ht⟩,h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨a,ha,hat⟩ := List.mem_flatMap.mp ht
    obtain ⟨k,hk,hs⟩ := List.mem_flatMap.mp ((one_law _ i a s non).mpr (List.mem_flatMap.mpr ⟨t,hat,h⟩))
    exact ⟨k,⟨a,ha,hk⟩,hs⟩

theorem ranges (o : OWLSource v) :
    let src := Pointed.laws (compile o)
    (o.normalize.rangeOK → src.rangeOK) ∧
    (o.normalize.expandedRangeOK → src.expandedRangeOK) := by
  let src := Pointed.laws (compile o)
  let label (c : Expr v) : Expr v := .atom (marker o.normalize.expressions c)
  have chains (rs r) : Statement.chain rs r ∈ src.axioms ↔ .chain rs r ∈ o.normalize.axioms := by
    rw [kept o _ (by simp)]
    constructor
    · rintro ⟨a,ha,h⟩
      cases a <;> simp_all [lower]
    · exact fun h => ⟨_,h,List.mem_cons_self ..⟩
  have equiv (rs) : Statement.equivRoles rs ∈ src.axioms ↔ .equivRoles rs ∈ o.normalize.axioms := by
    rw [kept o _ (by simp)]
    constructor
    · rintro ⟨a,ha,h⟩
      cases a <;> simp_all [lower]
    · exact fun h => ⟨_,h,List.mem_cons_self ..⟩
  have image (r c) : Statement.range r c ∈ src.axioms ↔
      ∃ e, Statement.range r e ∈ o.normalize.axioms ∧ label e = c := by
    rw [kept o _ (by simp)]
    constructor
    · rintro ⟨a,ha,h⟩
      cases a <;> simp only [lower,List.mem_cons,List.not_mem_nil,or_false,
        reduceCtorEq,Statement.range.injEq] at h <;> try contradiction
      rcases h with ⟨rfl,rfl⟩
      exact ⟨_,ha,rfl⟩
    · exact fun ⟨_,h,eq⟩ => ⟨_,h,eq ▸ List.mem_cons_self ..⟩
  refine ⟨?_,expanded_image chains equiv image⟩
  intro valid pre last sup c hp chain imposed
  obtain ⟨e,he,eq⟩ := (imposed_image chains image sup c).mp imposed
  exact (imposed_image chains image last c).mpr
    ⟨e,valid pre last sup e hp ((chains ..).mp chain) he,eq⟩

private theorem guard_safe (p) (c : Expr v) : (guard c).safe p ↔ c.safe p := by
  induction c <;> simp [guard,Expr.safe,E, *]

private def Safe (p : Role → Prop) (s : Statement v) := ∀ c ∈ s.classes, c.safe p

private theorem lower_safe (p) (tab) (s : Statement v) (h : Safe p s) :
    ∀ t ∈ lower tab s, Safe p t := by
  cases s <;> simp_all [Safe,Statement.classes,lower,guard_safe,E,Expr.safe]

private def ok (p : Role → Prop) (i : Nat) (a : OWLAxiom v) :=
  (∀ t ∈ (Pointed.splitAxiom i a).1, Safe p t) ∧
  (∀ b, (Pointed.splitAxiom i a).2 = some b → b.type.safe p)

private theorem safe_one (p) (i) (tab) (a : OWLAxiom v) (h : ∀ s ∈ a.normalize, Safe p s) :
    ∀ k ∈ translate tab a, ok p i k := by
  have general : ∀ k ∈ (a.normalize.flatMap (lower tab)).map OWLAxiom.core, ok p i k := by
    intro k hk
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
    obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
    simpa [ok,Pointed.splitAxiom,OWLAxiom.normalize] using lower_safe p tab s (h s hs) t ht
  cases a <;> first
    | exact general
    | simp [translate,ok,Pointed.splitAxiom,OWLAxiom.normalize,forbidAssertion,classAssertion,
         Safe,Statement.classes,Expr.safe,guard_safe,hasObjectValue,hasDataValue] at h ⊢
  all_goals first
    | split <;> simp_all [OWLAxiom.normalize,forbidAssertion,classAssertion,Safe,
        Statement.classes,Expr.safe,guard_safe,hasObjectValue,hasDataValue]
    | exact h
  rename_i eq
  rw [←eq.2,guard_safe]
  exact h

theorem profile (o : OWLSource v) (scope) (p : Role → Prop)
    (safe : ∀ c ∈ o.normalize.expressions, c.safe p) (fs k q)
    (mem : q ∈ (requestsFor (Pointed.translate (compile o) scope).compile fs k).queries) :
    (o.normalize.rangeOK → queryRangeOK (SingleAlphabet.exportQuery q)) ∧
    (o.normalize.expandedRangeOK → queryExpandedRangeOK (SingleAlphabet.exportQuery q)) := by
  let i := Pointed.marker (compile o)
  simp only [Source.expressions,OWLSource.normalize,List.forall_mem_cons,List.forall_mem_flatMap] at safe
  have all : ∀ k ∈ (compile o).axioms, ok p i k := by
    simp only [compile,List.forall_mem_append,List.forall_mem_flatMap]
    refine ⟨?_,fun a ha => safe_one _ _ _ _ (safe.2.2 a ha)⟩
    simp [setup,ok,Pointed.splitAxiom,OWLAxiom.normalize,Safe,Statement.classes,Expr.safe,E]
  have laws : ∀ c ∈ (Pointed.laws (compile o)).expressions, c.safe p := by
    simp only [Source.expressions,Pointed.laws,List.forall_mem_cons,List.forall_mem_flatMap]
    exact ⟨(guard_safe ..).mpr safe.1,(guard_safe ..).mpr safe.2.1,fun a ha => (all a ha).1⟩
  have facts : ∀ a ∈ Pointed.assertions (compile o), a.type.safe p := by
    intro b hb
    obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hb
    exact (all a ha).2 b eq
  have t := Pointed.query_profile _ _ scope p laws facts fs k q mem
  exact ⟨t.1 ∘ (ranges o).1,t.2 ∘ (ranges o).2⟩

end ModalEL.Presence
