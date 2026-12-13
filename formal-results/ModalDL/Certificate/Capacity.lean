import ModalDL.Certificate.Correct

/-!
Only positive capacity queries are needed. A request lists signed
range tests and a binary threshold. The interpretation is shared by
all rows and all certificates for the ontology.
-/
namespace ModalDL.Certificate
open DL Roles Target Time Balance Classical
noncomputable section
variable {A B K : Type}

abbrev Pattern := List (Nat × Bool)
def matchesAll (d : DataMap) (p : Pattern) (v : d.Val) :=
  ∀ a ∈ p, (d.mem a.1 v ↔ a.2=true)

def signed (a : Nat × Bool) : D := .pair (.num a.1) (switch a.2)
def request (u : D) (p : Pattern) (k : Nat) : D := .pair u (.pair (D.seq signed p) (.num k))

def capacity (d : Datatypes) : Decision where
  Input := D × Pattern × Nat
  legal _ := True
  yes a := Count a.2.2 (matchesAll (d a.1) a.2.1)
  code a := request a.1 a.2.1 a.2.2

/-- Allocate one value to each occurrence. Distinct keys have
disjoint pools, and the count for a key includes all its occurrences. -/
theorem allocate (xs : List A) (f : A → K) (q : K → B → Prop)
    (disjoint : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y, q (f a) y → q (f b) y → f a=f b)
    (rich : ∀ a ∈ xs, Count (takeCount xs (fun z => f z=f a)) (q (f a))) :
    ∃ g : Fin xs.length → B,
      (∀ i, q (f (xs.get i)) (g i)) ∧ ∀ i j, g i=g j → i=j := by
  let k (i) := f (xs.get i)
  let group (z) := Balance.choose (fun i => k i=z) (List.finRange xs.length)
  have mem (z i) : i ∈ group z ↔ k i=z := (mem_choose _).trans (and_iff_right (fin_mem _))
  have amount (z) : Count (group z).length (q z) := by
    by_cases h : ∃ a ∈ xs, f a=z
    · obtain ⟨a,u,rfl⟩ := h
      apply count_le (rich _ u)
      apply (index_count xs (fun v => f v=f a) _).mp
      refine ⟨(group (f a)).get,fun i => (mem _ _).mp (List.get_mem ..),?_⟩
      exact fun _ _ => get_inj (nodup_filter _ (Graph.range_nodup _))
    · have e : group z=[] := List.eq_nil_iff_forall_not_mem.mpr
        (fun i u => h ⟨_,xs.get_mem i,(mem z i).mp u⟩)
      rw [e]; exact zero_count _
  let bin (z) (i) (h : k i=z) : Fin (group z).length :=
    ⟨(group z).idxOf i,List.idxOf_lt_length ((mem _ _).mpr h)⟩
  let pick (z i) (h : k i=z) := (amount z).choose (bin z i h)
  let g (i) := pick (k i) i rfl
  have hit (i) : q (k i) (g i) := (amount _).choose_spec.1 _
  have uniq (z w i j) (hi : k i=z) (hj : k j=w) (e : z=w)
      (u : pick z i hi=pick w j hj) : i=j := by
    cases e
    exact ((at_idx ((mem _ _).mpr hi)).symm.trans
      (congrArg (group z).get ((amount z).choose_spec.2 _ _ u))).trans (at_idx ((mem _ _).mpr hj))
  exact ⟨g,hit,fun i j e => uniq _ _ i j rfl rfl
    (disjoint _ (xs.get_mem i) _ (xs.get_mem j) _ (hit i) (e.symm ▸ hit j)) e⟩

namespace Values

def bit (w : D) (i : Nat) := D.num i ∈ w.list
def vector (rs : List Nat) (w : D) : Pattern :=
  rs.map fun i => (i,decide (bit w i))

theorem spec {rs w} {d : DataMap} {v} :
    matchesAll d (vector rs w) v ↔ ∀ i ∈ rs, (d.mem i v ↔ bit w i) := by
  simp [matchesAll,vector]

theorem separate {rs x y} {d : DataMap} {v}
    (h : matchesAll d (vector rs x) v) (k : matchesAll d (vector rs y) v) :
    vector rs x=vector rs y := by
  apply List.map_congr_left
  intro i hi
  simp only [propext (((spec.mp h) i hi).symm.trans ((spec.mp k) i hi))]

end Values
end
end ModalDL.Certificate
