import ModalDL.OWL.Layer

/-! A definitional extension is conservative on the original signature.
Even indices carry the source atoms and odd indices name subexpressions.
The list may contain duplicates. The first index is used throughout. -/
namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory}

abbrev Table (s : Sig) := List (Concept s)

def pool (roots : List (Concept s)) : Table s := roots.flatMap Concept.parts

def ref (t : Table s) (c : Concept s) : Expr s := .atom (2*t.idxOf c+1)

def definitions (t : Table s) : List (Expr s × Expr s) :=
  t.flatMap fun c => [(ref t c,layer (ref t) c),(layer (ref t) c,ref t c)]

def Defined {dm} (f : Frame s dm) (t : Table s) :=
  ∀ w, ∀ p ∈ definitions t, ∀ x, eval f p.1 w x → eval f p.2 w x

theorem defined_iff {dm} (f : Frame s dm) (t : Table s) :
    Defined f t ↔ ∀ c ∈ t, ∀ w x, eval f (ref t c) w x ↔ eval f (layer (ref t) c) w x := by
  simp only [Defined,definitions,List.forall_mem_flatMap,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨fun h c hc w x => ⟨(h w c hc).1 x,(h w c hc).2 x⟩,
    fun h w c hc => ⟨fun x => (h c hc w x).mp,fun x => (h c hc w x).mpr⟩⟩

theorem root_mem {rs : List (Concept s)} {c} (h : c ∈ rs) : c ∈ pool rs := by
  exact List.mem_flatMap.mpr ⟨_,h,by rw [Concept.parts_eq]; simp⟩

theorem child_mem {rs : List (Concept s)} {c e} (h : c ∈ pool rs)
    (g : e ∈ c.children) : e ∈ pool rs := by
  have sub (b : Concept s) (hc : c ∈ b.parts) : e ∈ b.parts := by
    induction b <;> rw [Concept.parts_eq] at hc ⊢
    all_goals
      rcases List.mem_cons.mp hc with rfl|hc
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,g,by rw [Concept.parts_eq]; simp⟩)
      · simp only [Concept.children,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.mem_append,List.not_mem_nil] at hc ⊢
        all_goals
          apply List.mem_cons_of_mem
          first
          | solve_by_elim
          | rcases hc with a|b
            · exact List.mem_append_left _ (by solve_by_elim)
            · exact List.mem_append_right _ (by solve_by_elim)
  obtain ⟨b,hb,k⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨_,hb,sub _ k⟩

def extension (d : Directory) (f : Frame s d.map) (t : Table s) : Valuation f :=
  fun i w x => if i % 2 = 0 then (f.loc w).atom (i/2) x
    else ∃ c, t[i/2]? = some c ∧ truth d f c w x

def project {dm} (f : Frame s dm) : Valuation f := fun i w => (f.loc w).atom (original i)

theorem extension_old (f : Frame s d.map) (t : Table s) (i w x) :
    extension d f t (original i) w x ↔ atoms f i w x := by
  simp [original,extension,atoms]

theorem extension_ref (f : Frame s d.map) (t : Table s) (c) (hc : c ∈ t) :
    Matches (d:=d) (f:=f) (atoms f) (extension d f t) (ref t) c := by
  intro w x
  have e : t[t.idxOf c]? = some c := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length hc)]
    exact congrArg some (at_idx hc)
  change extension d f t (2*t.idxOf c+1) w x ↔ truth d f c w x
  rw [extension,if_neg (by omega),show (2*t.idxOf c+1)/2 = t.idxOf c by omega,e]
  simp

theorem extension_defined (f : Frame s d.map) (rs : List (Concept s)) :
    Defined (assign f (extension d f (pool rs))) (pool rs) := by
  apply (defined_iff ..).mpr
  intro c hc w x
  exact (extension_ref f _ c hc w x).trans
    (eval_layer (d:=d) (f:=f) (extension_old f _) (ref (pool rs)) c
      (fun e he => extension_ref f _ e (child_mem hc he)) w x).symm

theorem project_ref {f : Frame s d.map} {rs : List (Concept s)}
    (g : Defined f (pool rs)) (c) (h : c ∈ pool rs) :
    Matches (d:=d) (f:=f) (project f) (atoms f) (ref (pool rs)) c := by
  have step (b) (hb : b ∈ pool rs)
      (ih : ∀ e ∈ b.children, Matches (d:=d) (f:=f) (project f) (atoms f) (ref (pool rs)) e) :
      Matches (d:=d) (f:=f) (project f) (atoms f) (ref (pool rs)) b := by
    intro w x
    exact ((defined_iff ..).mp g b hb w x).trans
      (eval_layer (d:=d) (f:=f) (u:=project f) (v:=atoms f) (fun _ _ _ => Iff.rfl)
        (ref (pool rs)) b ih w x)
  induction c <;> apply step _ h <;> intro e he <;> have k := child_mem h he
  all_goals
    simp only [Concept.children,List.mem_cons,List.not_mem_nil,or_false] at he
    all_goals
      first
      | subst e; solve_by_elim
      | rcases he with rfl|rfl <;> solve_by_elim

end ModalDL.OWL
