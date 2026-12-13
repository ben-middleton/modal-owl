import ModalDL.OWL.Facts

namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory}

theorem Law.correct {f : Frame s d.map} {u v : Valuation f} {t : Table s}
    (old : ∀ i w x, v (original i) w x ↔ u i w x)
    (w) (l : Law s) (h : ∀ c ∈ l.roots, Matches (d:=d) (f:=f) u v (ref t) c) :
    l.satisfied (assign f v) w t ↔ l.holds d (assign f u) w := by
  cases l <;> simp only [roots] at h <;>
    simp only [satisfied,roles,datas,inclusions,keys,holds,List.not_mem_nil,
      false_implies,implies_true,true_and,and_true]
  case sub c e =>
    simp only [List.forall_mem_singleton,h c (by simp) w,h e (by simp) w]
    rfl
  case equivalent cs =>
    simp only [List.forall_mem_flatMap,eqv_iff]
    apply pairs_congr
    intro a ha b hb
    exact forall_congr' fun x => iff_congr (h a ha w x) (h b hb w x)
  case disjoint => exact apart_iff w _ h
  case disjointUnion i cs =>
    rw [List.forall_mem_append,eqv_iff]
    exact and_congr (forall_congr' fun x =>
      iff_congr (old i w x) (union_iff w x cs h)) (apart_iff w cs h)
  case chain => simp only [List.forall_mem_singleton]; rfl
  case sameRoles rs =>
    rw [List.forall_mem_flatMap]
    exact pairs_congr rs _ _ (fun _ _ _ _ => roleEq_iff ..)
  case disjointRoles rs =>
    rw [List.forall_mem_map]
    exact pairs_congr rs _ _ (fun _ _ _ _ => Iff.rfl)
  case inverse r a =>
    rw [roleEq_iff]
    simp only [inverse_iff]; rfl
  case domain r c =>
    simp only [List.forall_mem_singleton,eval,and_true,h c (by simp) w]
    exact ⟨fun g x y e => g x ⟨y,e⟩,fun g x ⟨y,e⟩ => g x y e⟩
  case range r c =>
    simp only [List.forall_mem_singleton,eval,eval_only,h c (by simp) w,true_implies]; rfl
  case functional r =>
    simp only [List.forall_mem_singleton,eval_func]; rfl
  case inverseFunctional r =>
    simp only [List.forall_mem_singleton,eval_func,Functional,inverse_iff]; rfl
  case reflexive r =>
    simp only [List.forall_mem_singleton,RoleLaw.holds,walk]
    exact ⟨fun a x => a x x rfl,fun a x _ e => e ▸ a x⟩
  case irreflexive r =>
    simp only [List.forall_mem_singleton,eval,true_implies]; rfl
  case symmetric r =>
    simp only [List.forall_mem_singleton,singleton_iff,inverse_iff]; rfl
  case asymmetric r =>
    simp only [List.forall_mem_singleton,RoleLaw.holds,inverse_iff]; rfl
  case transitive r =>
    simp only [List.forall_mem_singleton,RoleLaw.holds,walk,exists_eq_right]
    exact ⟨fun h x y z e g => h x z ⟨y,e,g⟩,fun h x z ⟨y,e,g⟩ => h x y z e g⟩
  case dataSub => simp only [List.forall_mem_singleton]; rfl
  case sameData ps =>
    rw [List.forall_mem_flatMap]
    apply pairs_congr
    intro a _ b _
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      DataLaw.holds,both_iff₂]; rfl
  case disjointData ps =>
    rw [List.forall_mem_map]
    exact pairs_congr ps _ _ (fun _ _ _ _ => Iff.rfl)
  case dataDomain p c =>
    simp only [List.forall_mem_singleton,eval_data_all,count_one,h c (by simp) w]
    exact ⟨fun g x v e => g x ⟨v,e⟩,fun g x ⟨v,e⟩ => g x v e⟩
  case dataRange =>
    simp only [List.forall_mem_singleton,DataLaw.holds,d.atIndex,Range.accepts]; rfl
  case dataFunctional =>
    simp only [List.forall_mem_singleton,eval,eval_data_all,true_implies]
    exact atMostOne _
  case key k =>
    simp only [List.forall_mem_singleton]
    exact key_iff w k (h k.cls (by simp))
  case same as =>
    rw [List.forall_mem_map]
    apply pairs_congr
    intro a _ b _
    simp only [rigid,eval,forall_eq]; rfl
  case different as =>
    rw [List.forall_mem_map]
    apply pairs_congr
    intro a _ b _
    simp only [rigid,eval,forall_eq]; rfl

namespace Document
variable (o : Document s)

theorem valid_iff {f : Frame s d.map} {u v : Valuation f} {t : Table s}
    (old : ∀ i w x, v (original i) w x ↔ u i w x)
    (defn : Defined (assign f v) t)
    (m : ∀ c ∈ o.roots, Matches (d:=d) (f:=f) u v (ref t) c) :
    Valid (o.normalize t).input (assign f v) ↔ o.models d (assign f u) := by
  rw [split,and_iff_right defn]
  exact and_congr
    (forall_congr' fun w => forall_congr' fun l => imp_congr_right fun hl =>
      Law.correct (f:=f) old w l (fun _ h => m _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,h⟩))))
    (forall_congr' fun a => imp_congr_right fun ha => Fact.correct (f:=f) a
      (fun _ h => m _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,h⟩))))

theorem extend {f : Frame s d.map} (h : o.models d f) {rs : List (Concept s)}
    (incl : ∀ c ∈ o.roots, c ∈ rs) :
    Valid (o.normalize (pool rs)).input (assign f (extension d f (pool rs))) :=
  (o.valid_iff (f:=f) (extension_old f _) (extension_defined f rs)
    (fun _ hc => extension_ref f _ _ (root_mem (incl _ hc)))).mpr h

theorem recover {f : Frame s d.map} {rs : List (Concept s)}
    (incl : ∀ c ∈ o.roots, c ∈ rs) (h : Valid (o.normalize (pool rs)).input f) :
    o.models d (assign f (project f)) := by
  have g := ((o.split _ f).mp h).1
  exact (o.valid_iff (f:=f) (d:=d) (u:=project f) (v:=atoms f) (fun _ _ _ => Iff.rfl)
    g (fun _ hc => project_ref g _ (root_mem (incl _ hc)))).mp h

theorem normalize_correct (d : Directory) {rs : List (Concept s)}
    (incl : ∀ c ∈ o.roots, c ∈ rs) :
    (o.normalize (pool rs)).consistent d.map ↔ ∃ f, o.models d f :=
  ⟨fun ⟨_,h⟩ => ⟨_,o.recover incl h⟩,fun ⟨_,h⟩ => ⟨_,o.extend h incl⟩⟩

end Document
end ModalDL.OWL
