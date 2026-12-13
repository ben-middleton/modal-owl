import ModalDL.OWL.Hierarchy

/-! Emit the guarded lower-bound instances in surface syntax. A
normalized expression is read as a surface expression, retaining every
subexpression and using a singleton enumeration for each nominal. -/
namespace ModalDL.OWL.Objects
open DL Roles Time
variable {s : Sig} {d : Directory} {S : Role s → Prop}

def showC : Expr s → Concept s
  | .top => .top
  | .atom i => .atom i
  | .nom a => .oneOf [a]
  | .label i => nomatch i
  | .neg c => .neg (showC c)
  | .conj a b => .both (showC a) (showC b)
  | .ex r c => .some r (showC c)
  | .ge k r c => .card .minimum k r (showC c)
  | .self r => .self r
  | .data t => .dataCard .minimum t.k t.prop (Range.read t.range)
  | .modal .dia c => .possible (showC c)
  | .modal .box c => .necessary (showC c)

theorem showC_truth (f : Frame s d.map) (c : Expr s) (w x) :
    truth d f (showC c) w x ↔ eval f c w x := by
  induction c generalizing w x with
  | label i => exact nomatch i
  | modal k c ih => cases k <;> simp [showC,truth,eval,ih]
  | ge k r c ih => exact count_congr k (fun y => and_congr Iff.rfl (ih w y))
  | data => rfl
  | _ => simp [showC,truth,eval, *]

theorem showC_safe (c : Expr s) (h : safe S c) : ∀ a ∈ (showC c).parts, a.safeAt S := by
  induction c with
  | label i => exact nomatch i
  | modal k c ih => cases k <;> simp only [showC,Concept.parts,List.forall_mem_cons] <;> exact ⟨trivial,ih h⟩
  | conj c e ih jh =>
    simp only [showC,Concept.parts,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨trivial,ih h.1,jh h.2⟩
  | ge k r c ih =>
    simp only [showC,Concept.parts,List.forall_mem_cons]
    exact ⟨h.1,ih h.2⟩
  | neg _ ih | ex _ _ ih =>
    simp only [showC,Concept.parts,List.forall_mem_cons]
    exact ⟨trivial,ih h⟩
  | self r =>
    simp [showC,Concept.parts,Concept.safeAt]
    exact h
  | _ => simp [showC,Concept.parts,Concept.safeAt]

def showR : RoleLaw s → Law s
  | .incl w r => .chain w r
  | .apart r u => .disjointRoles [r,u]

def showP (p : Expr s × Expr s) : Law s := .sub (showC p.1) (showC p.2)

theorem showR_roles (r : RoleLaw s) : (showR r).roles = [r] := by
  cases r <;> rfl

theorem showR_truth (f : Frame s d.map) (w) (r : RoleLaw s) :
    (showR r).holds d f w ↔ r.holds (f.loc w).rel := by
  cases r with
  | incl => rfl
  | apart => simp [showR,Law.holds,RoleLaw.holds]

def document (b : Lower.Batch) (facts : List (Fact b.sig)) : Document b.sig :=
  ⟨b.ontology.input.roles.map showR ++ b.ontology.input.sub.map showP,facts⟩

variable (b : Lower.Batch) (fs : List (Fact b.sig))

theorem role_eq :
    (document b fs).laws.flatMap Law.roles = b.ontology.input.roles := by
  have e (p : Expr b.sig × Expr b.sig) : (showP p).roles = [] := rfl
  simp [document,List.flatMap_map,Function.comp_def,showR_roles,e]

theorem doc_truth (f : Frame b.sig d.map) :
    (document b fs).models d f ↔ DL.Valid b.ontology.input f ∧ ∀ a ∈ fs, a.holds d f := by
  have law (w) : (∀ l ∈ (document b fs).laws, l.holds d f w) ↔
      Laws b.ontology.input (f.loc w) (view f w) := by
    simp only [document,List.forall_mem_append,List.forall_mem_map,showR_truth]
    simp only [showP,Law.holds,showC_truth]
    exact ⟨fun h => ⟨h.1,by simp [Lower.Batch.ontology],h.2,by simp [Lower.Batch.ontology]⟩,
      fun h => ⟨h.roles,h.sub⟩⟩
  have nil : Required (view f f.point) b.ontology.input.here := by
    simp [Required,Lower.Batch.ontology]
  simp only [Document.models,law,DL.Valid,nil,and_true]
  rfl

theorem sub_safe {S : Role b.sig → Prop} (h : Roles.Valid b.ontology.input S) (p) (hp : p ∈ b.ontology.input.sub) :
    ∀ a ∈ (showP p).roots, ∀ c ∈ a.parts, c.safeAt S := by
  have a := h.roots p.1 (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem hp))))
  have e := h.roots p.2 (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem hp))))
  intro t ht
  simp only [showP,Law.roots,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact showC_safe _ a
  · exact showC_safe _ e

theorem doc_profile (h : b.valid) (qs : List (Concept b.sig))
    (g : ∀ S, ∀ a ∈ fs.flatMap Fact.roots ++ qs, ∀ c ∈ a.parts, c.safeAt S) :
    admissible (document b fs) ((document b fs).roots ++ qs) := by
  obtain ⟨S,h⟩ := b.profile h
  refine ⟨S,?_,?_,?_⟩
  · rw [role_eq]
    exact h.toBase
  · intro l hl
    rcases List.mem_append.mp hl with a|a
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp a
      cases r <;> trivial
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
      trivial
  · intro c hc
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
    rw [Document.roots,List.append_assoc] at ha
    rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨l,hl,ha⟩ := List.mem_flatMap.mp ha
      rcases List.mem_append.mp hl with e|e
      · obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
        cases r <;> contradiction
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
        exact sub_safe b h p hp a ha c hc
    · exact g S a ha c hc

end ModalDL.OWL.Objects
