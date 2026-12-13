import ModalDL.Presence.Restriction
import ModalDL.Presence.Profile

/-! The old problem reduces back to the public one. Make every position
total explicitly using its singleton and the universal object property.
Neither the class vocabulary nor the role grammar changes. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

def requireHere (a : Person s) : Law s := .sub .top (.value .top a)

def persist (o : Document s) : Document s :=
  { relativeDoc o with laws := (people s).map requireHere ++ (relativeDoc o).laws }

theorem persist_roles (o : Document s) :
    (persist o).laws.flatMap Law.roles = o.laws.flatMap Law.roles := by
  have roles (l : Law s) : (relativeLaw l).roles = l.roles := by cases l <;> rfl
  simp only [persist,relativeDoc,List.flatMap_append,List.flatMap_map,Function.comp_def,roles]
  have empty : (people s).flatMap (fun a => (requireHere a).roles) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [empty,List.nil_append]

theorem relative_roots (l : Law s) : (relativeLaw l).roots = l.roots.map relative := by
  cases l <;> rfl

theorem relative_facts (a : Fact s) : (relativeFact a).roots = a.roots.map relative := by
  cases a <;> rfl

theorem relative_operands (q : Ask s) : (relativeAsk q).operands = q.operands.map relative := by
  cases q <;> rfl

theorem persist_profile {o : Document s} {q : Ask s} (h : admissible o (q.roots o)) :
    admissible (persist o) ((relativeAsk q).roots (persist o)) := by
  obtain ⟨S,g⟩ := h
  have safe (c : Concept s) :
      (∀ t ∈ (relative c).parts, t.safeAt S) ↔ (∀ t ∈ c.parts, t.safeAt S) := by
    induction c <;> simp only [relative,Concept.parts,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,List.forall_mem_append,Concept.safeAt,true_and] at * <;>
      simp_all
  refine ⟨S,?_,?_,?_⟩
  · rw [persist_roles]; exact g.toBase
  · have same (l : Law s) : (relativeLaw l).simple S ↔ l.simple S := by cases l <;> rfl
    simp only [persist,relativeDoc,List.forall_mem_append,List.forall_mem_map,same]
    exact ⟨fun _ _ => trivial,g.roles⟩
  · have orig := g.terms
    simp only [persist,relativeDoc,Ask.roots,Document.roots,OWL.pool,List.flatMap_append,
      List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
      relative_roots,relative_facts,relative_operands,safe] at orig ⊢
    exact ⟨⟨⟨by simp [requireHere,Law.roots,Concept.parts,Concept.safeAt],orig.1.1⟩,orig.1.2⟩,orig.2⟩

theorem persist_models (o : Document s) (f : Frame s d.map) :
    Models (persist o) d f ↔ Models (relativeDoc o) d f ∧ Everywhere f := by
  have every (a : Person s) : a ∈ people s := by cases a <;> simp [people,fin_mem]
  simp only [persist,Models,List.forall_mem_append,List.forall_mem_map,every,true_implies]
  constructor
  · rintro ⟨total,dom,laws,facts⟩
    refine ⟨⟨total,dom,fun w => (laws w).2,facts⟩,?_⟩
    intro w a
    obtain ⟨x,hx⟩ := dom.1 w
    exact ((laws w).1 a x ⟨hx,hx⟩).2.2.2
  · rintro ⟨⟨total,dom,laws,facts⟩,all⟩
    exact ⟨total,dom,fun w => ⟨fun a x hx => ⟨hx.1,hx.1,trivial,all w a⟩,laws w⟩,facts⟩

theorem persist_correct (o : Document s) (q : Ask s) (d : Directory) :
    answer (persist o) d (relativeAsk q) ↔ q.answer o d := by
  have put (f : Frame s d.map) (h : o.models d f) : Models (persist o) d (full f) :=
    (persist_models o _).mpr ⟨(full_models f o).mp h,fun _ _ => ⟨_,rfl⟩⟩
  have get (f : Frame s d.map) (h : Models (persist o) d f) :
      ∃ v : View f, o.models d (frame v) := by
    obtain ⟨ok,ev⟩ := (persist_models o f).mp h
    exact ⟨restrict f ok.2.1 ev,(view_models _ ok.1 o).mpr ok⟩
  cases q with
  | consistency =>
    constructor
    · rintro ⟨f,h⟩
      obtain ⟨v,hv⟩ := get f h
      exact ⟨_,hv⟩
    · exact fun ⟨f,h⟩ => ⟨full f,put f h⟩
  | satisfiability c =>
    constructor
    · rintro ⟨f,h,x,hx⟩
      obtain ⟨v,hv⟩ := get f h
      obtain ⟨y,rfl⟩ := (v f.point).onto x (present f (relative c) _ _ hx)
      exact ⟨_,hv,y,(view_member v _ _ _).mpr hx⟩
    · exact fun ⟨f,h,x,hx⟩ => ⟨full f,put f h,f.id f.point x,(full_member f c _ _).mp hx⟩
  | instanceOf a c =>
    constructor
    · exact fun h f g => (full_member f c _ _).mpr (h (full f) (put f g))
    · intro h f ok
      obtain ⟨v,hv⟩ := get f ok
      have yes := (view_member v c f.point ((v f.point).l.rigid a)).mp (h _ hv)
      simpa only [Local.rigid,Carrier.person] using yes
  | subclass c e =>
    constructor
    · exact fun h f g w x hx => (full_member f e w x).mpr
        (h (full f) (put f g) w (f.id w x) ((full_member f c w x).mp hx))
    · intro h f ok w x hx
      obtain ⟨v,hv⟩ := get f ok
      obtain ⟨y,rfl⟩ := (v w).onto x (present f (relative c) w x hx)
      exact (view_member v e w y).mp (h _ hv w y ((view_member v c w y).mpr hx))

end ModalDL.Presence
