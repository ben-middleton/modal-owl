import ModalDL.OWL.Normalize

namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory} {dm : DataMap} {A B : Type}

theorem pairs_congr (xs : List A) (p : A × A → Prop) (q : A → A → Prop)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, p (a,b) ↔ q a b) :
    (∀ z ∈ pairs xs, p z) ↔ xs.Pairwise q := by
  rw [← pairs_iff]
  refine forall_congr' fun z => imp_congr_right fun hz => ?_
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,e⟩ := List.mem_flatMap.mp e
  split at e
  · rw [List.mem_singleton] at e
    subst z
    exact h _ (xs.get_mem i) _ (xs.get_mem j)
  · contradiction

theorem both_iff (p q : A → Prop) :
    ((∀ x, p x → q x) ∧ (∀ x, q x → p x)) ↔ ∀ x, p x ↔ q x :=
  ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

theorem both_iff₂ (p q : A → B → Prop) :
    ((∀ x y, p x y → q x y) ∧ (∀ x y, q x y → p x y)) ↔ ∀ x y, p x y ↔ q x y :=
  ⟨fun h x y => ⟨h.1 x y,h.2 x y⟩,fun h => ⟨fun x y => (h x y).mp,fun x y => (h x y).mpr⟩⟩

theorem singleton_iff (r : Role s → A → A → Prop) (a b) :
    RoleLaw.holds r (.incl [a] b) ↔ ∀ x y, r a x y → r b x y := by
  simp [RoleLaw.holds,walk]

theorem roleEq_iff (l : Local s dm) (a b) :
    (∀ r ∈ Law.roleEq a b, r.holds l.rel) ↔ ∀ x y, l.rel a x y ↔ l.rel b x y := by
  simp only [Law.roleEq,List.forall_mem_cons,singleton_iff,List.not_mem_nil,
    false_implies,implies_true,and_true,both_iff₂]

theorem eqv_iff (f : Frame s dm) (w a b) :
    (∀ p ∈ Law.eqv a b, ∀ x, eval f p.1 w x → eval f p.2 w x) ↔
    ∀ x, eval f a w x ↔ eval f b w x := by
  simp only [Law.eqv,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,both_iff]

theorem eval_func (f : Frame s dm) (w r) :
    (∀ x, eval f (Law.func r).1 w x → eval f (Law.func r).2 w x) ↔
      Functional ((f.loc w).rel r) := by
  simp only [Law.func,eval,true_implies,and_true,atMostOne]

theorem inverse_iff (l : Local s dm) (r x y) : l.rel (Role.inv r) x y ↔ l.rel r y x :=
  Role.inverse l.edges r x y

theorem eval_data_all (f : Frame s d.map) (w x p k) :
    eval f (data p .all k) w x ↔ Count k ((f.loc w).row x p) := by
  simp only [eval_data,Range.accepts,and_true]

theorem apart_iff {f : Frame s d.map} {u v : Valuation f} {t : Table s} (w) (cs)
    (h : ∀ c ∈ cs, Matches (d:=d) (f:=f) u v (ref t) c) :
    (∀ p ∈ Law.apart t cs, ∀ x, eval (assign f v) p.1 w x → eval (assign f v) p.2 w x) ↔
      cs.Pairwise (fun c e => ∀ x, truth d (assign f u) c w x → ¬truth d (assign f u) e w x) := by
  rw [Law.apart,List.forall_mem_map]
  apply pairs_congr
  intro c hc e he
  simp only [eval,h c hc w,h e he w]
  rfl

theorem union_iff {f : Frame s d.map} {u v : Valuation f} {t : Table s} (w x) (cs : List (Concept s))
    (h : ∀ c ∈ cs, Matches (d:=d) (f:=f) u v (ref t) c) :
    eval (assign f v) (union (cs.map (ref t))) w x ↔
      ∃ c ∈ cs, truth d (assign f u) c w x := by
  rw [eval_union,Query.any_map]
  exact exists_congr fun c => and_congr_right fun hc => h c hc w x

theorem key_iff {f : Frame s d.map} {u v : Valuation f} {t : Table s} (w)
    (k : Key s (Concept s)) (h : Matches (d:=d) (f:=f) u v (ref t) k.cls) :
    (k.map (ref t)).holds ((assign f v).loc w) (view (assign f v) w) ↔
    k.holds ((assign f u).loc w) (fun c x => truth d (assign f u) c w x) := by
  simp only [Key.holds,Key.map,view,h w]
  rfl

end ModalDL.OWL
