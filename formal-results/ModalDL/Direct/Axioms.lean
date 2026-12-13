import ModalDL.Direct.Transport

namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig} {d : Directory} {f : Frame s d.map} {l : Model s d.map} (e : Span f l)

theorem formula (c : Concept s) (a : allow false c) (w x) :
    truth d (one l.loc) (concept c) () (e.put w x) ↔ truth d f c w x :=
  expression e c false a w x (by simp)

include e

theorem disjoint (cs : List (Concept s)) (g : ∀ c ∈ cs, allow false c) :
    (cs.map concept).Pairwise (fun c a =>
      ∀ x, truth d (one l.loc) c () x → ¬truth d (one l.loc) a () x) ↔
    ∀ w, cs.Pairwise (fun c a => ∀ x, truth d f c w x → ¬truth d f a w x) := by
  refine pairwise cs concept ?_
  intro c hc a ha
  exact each e fun w x => imp_congr (formula e c (g c hc) w x)
    (not_congr (formula e a (g a ha) w x))

theorem law_iff (a : Law s) (g : permitted a) :
    (law a).holds d (one l.loc) () ↔ ∀ w, a.holds d f w := by
  cases a <;> simp only [permitted] at g <;> simp only [law,Law.holds]
  case sub c a =>
    exact each e fun w x => imp_congr (formula e c g.1 w x) (formula e a g.2 w x)
  case equivalent cs =>
    refine pairwise cs concept ?_
    intro c hc a ha
    exact each e fun w x => iff_congr (formula e c (g c hc) w x) (formula e a (g a ha) w x)
  case disjoint cs => exact disjoint e cs g
  case disjointUnion i cs =>
    rw [forall_and]
    refine and_congr (each e ?_) (disjoint e cs g)
    intro w x
    refine iff_congr (e.atoms i w x) ?_
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
      exact ⟨c,hc,(formula e c (g c hc) w x).mp h⟩
    · rintro ⟨c,hc,h⟩
      exact ⟨_,List.mem_map_of_mem hc,(formula e c (g c hc) w x).mpr h⟩
  case chain rs r => exact e.roles (.incl rs r) g
  case sameRoles rs =>
    exact pairwise rs old fun r hr t ht => same e r t (g r hr) (g t ht)
  case disjointRoles rs =>
    exact pairwise rs old fun r hr t ht => e.roles (.apart r t) ⟨g r hr,g t ht⟩
  case inverse r t =>
    have h := same e r t.inv g.1 (inverse_ok _ g.2)
    simp only [old_inv,inverse_iff] at h
    exact h
  case domain r c => exact edges e r g.1 fun w x _ => formula e c g.2 w x
  case range r c => exact edges e r g.1 fun w _ y => formula e c g.2 w y
  case functional r => exact functional e r g
  case inverseFunctional r =>
    have h := functional e r.inv (inverse_ok r g)
    simp only [old_inv,Functional,inverse_iff] at h
    exact h
  case reflexive r => exact each e fun w x => e.rel r g w x x
  case irreflexive r => exact each e fun w x => not_congr (e.rel r g w x x)
  case symmetric r => exact edges e r g fun w x y => e.rel r g w y x
  case asymmetric r => exact edges e r g fun w x y => not_congr (e.rel r g w y x)
  case transitive r => exact transitive e r g
  case dataDomain p c =>
    apply each e
    intro w x
    refine forall_congr' fun v => imp_congr ?_ (formula e c g w x)
    simp only [one,e.rows]
  case dataSub | dataRange | dataFunctional =>
    try simp only [Functional]
    apply each e
    intro w x
    simp only [one,e.rows]
  case sameData ps =>
    have h := pairwise (W:=f.World) ps id
      (P:=fun p q => ∀ x v, l.loc.row x p v ↔ l.loc.row x q v)
      (Q:=fun w p q => ∀ x v, (f.loc w).row x p v ↔ (f.loc w).row x q v)
      (fun p _ q _ => each e fun w x => by simp only [e.rows,id_eq])
    rw [List.map_id] at h
    exact h
  case disjointData ps =>
    have h := pairwise (W:=f.World) ps id
      (P:=fun p q => ∀ x v, l.loc.row x p v → ¬l.loc.row x q v)
      (Q:=fun w p q => ∀ x v, (f.loc w).row x p v → ¬(f.loc w).row x q v)
      (fun p _ q _ => each e fun w x => by simp only [e.rows,id_eq])
    rw [List.map_id] at h
    exact h
  case same as => exact rigidPairs e as id
  case different as => exact rigidPairs e as Not

omit e in
theorem rules_iff (l : Model s d.map) :
    (∀ a ∈ rules s, a.holds d (one l.loc) ()) ↔ eqv l := by
  simp only [rules,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Law.holds,eqv_iff]
  rfl

theorem models_iff {o : Document s} {q : Ask s} (g : Eligible o q) :
    (document o).models d (one l.loc) ↔ eqv l ∧ o.models d f := by
  have z : (∀ w, ∀ a ∈ (document o).laws, a.holds d (one l.loc) w) ↔
      (∀ a ∈ (document o).laws, a.holds d (one l.loc) ()) :=
    ⟨fun h => h (),fun h _ => h⟩
  rw [Document.models,z,Document.models]
  simp only [document,List.forall_mem_append,List.forall_mem_map,rules_iff,and_assoc]
  refine and_congr Iff.rfl (and_congr ⟨?_,?_⟩
    (forall_congr' fun a => imp_congr_right fun ha => fact_iff e a (g.facts _ ha)))
  · exact fun h w a ha => (law_iff e a (g.laws _ ha)).mp (h a ha) w
  · exact fun h a ha => (law_iff e a (g.laws _ ha)).mpr (fun w => h w a ha)

end ModalDL.Direct.Surface
