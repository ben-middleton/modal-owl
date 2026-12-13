import ModalDL.Join

/-! Semantic characterization of the four gate inclusions and the
guarded input. Activation entails all original class inclusions on
the full local domain. -/
namespace ModalDL.Lower.Batch
open DL Roles
variable (b : Batch) {d : DataMap} (f : Frame b.sig d) (w : f.World)

def active (i) := ∃ x, eval f (b.G i) w x
def read (i) := (b.symbols i).restrict (f.loc w)

structure Block (i : Fin b.count) : Prop where
  roles : ∀ r ∈ (b.item i).roles, r.holds (fun a => a.eval (b.read f w i).edge)
  whole : b.active f w i → ∀ x, eval f (b.G i) w x
  neg : ∀ x, eval f (b.H i) w x ↔ ¬eval f (b.G i) w x
  solution : b.active f w i → (b.item i).Solution (b.read f w i)

theorem block_iff :
    Laws b.ontology.input (f.loc w) (view f w) ↔ ∀ i, b.Block f w i := by
  constructor
  · intro h i
    have roles (r) (hr : r ∈ (b.item i).roles) :
        r.holds (fun a => a.eval (b.read f w i).edge) :=
      ((b.symbols i).law _ _).mp
        (h.roles _ (b.in_rules i _ (List.mem_map_of_mem hr)))
    have all (p) (hp : p ∈ b.gates i) := h.sub p (b.in_gates i p hp)
    have whole (a : b.active f w i) (y) : eval f (b.G i) w y := by
      obtain ⟨x,g⟩ := a
      apply Classical.byContradiction
      intro n
      exact all _ (List.mem_append_left _ (List.mem_cons_self ..)) x g ⟨y,trivial,n⟩
    refine ⟨roles,whole,?_,?_⟩
    · intro x
      exact ⟨all (b.H i,.neg (b.G i)) (by simp [gates]) x,
        all (.neg (b.G i),b.H i) (by simp [gates]) x⟩
    · intro a
      refine ⟨roles,?_,?_⟩
      · intro p hp x hx
        have tr := (b.symbols i).truth f w
        exact (tr p.2 x).mp (all _ (List.mem_append_right _ (List.mem_map_of_mem hp)) x
          ⟨whole a x,(tr p.1 x).mpr hx⟩)
      · obtain ⟨x,g⟩ := a
        obtain ⟨y,_,_,k⟩ := all _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..))) x g
        exact ⟨y,((b.symbols i).truth f w _ y).mp k⟩
  · intro h
    refine ⟨?_,by simp [ontology],?_,by simp [ontology]⟩
    · intro r hr
      obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact ((b.symbols i).law _ a).mpr ((h i).roles _ ha)
    · intro p hp x
      obtain ⟨i,_,hpi⟩ := List.mem_flatMap.mp hp
      have z := h i
      rcases List.mem_append.mp hpi with g|g
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at g
        rcases g with rfl|rfl|rfl|rfl
        · exact fun a ⟨y,_,n⟩ => n (z.whole ⟨x,a⟩ y)
        · intro a
          obtain ⟨y,hy⟩ := (z.solution ⟨x,a⟩).witness
          exact ⟨y,trivial,z.whole ⟨x,a⟩ y,((b.symbols i).truth f w _ y).mpr hy⟩
        · exact (z.neg x).mp
        · exact (z.neg x).mpr
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp g
        rintro ⟨g,hx⟩
        have tr := (b.symbols i).truth f w
        exact (tr a.2 x).mpr ((z.solution ⟨x,g⟩).sub _ ha x ((tr a.1 x).mp hx))

theorem active_positive (h : Valid b.ontology.input f) (i) (a : b.active f w i) :
    (b.item i).positive :=
  ⟨_,((b.block_iff f w).mp (h.1 w) i).solution a⟩

end ModalDL.Lower.Batch
