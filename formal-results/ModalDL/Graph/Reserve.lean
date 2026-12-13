import ModalDL.Graph.Check

namespace ModalDL.Graph
open DL Balance Classical
noncomputable section

variable {A C E X : Type} {p : A → Prop} {m : Nat}

def sample (m : Nat) (p : A → Prop) :=
  if h : Count m p then (List.finRange m).map h.choose else listing p

theorem sample_size (p : A → Prop) (m : Nat) : (sample m p).length ≤ m := by
  rw [sample]
  split
  · simp
  · rename_i h
    have k := bounded h
    rw [listing,dif_pos k]
    exact Nat.le_of_lt (Nat.lt_of_not_ge fun e => h ((k.choose_spec.count m).mpr e))

theorem sample_enough {k} (l : k ≤ m) (h : Count k p) :
    Count k (fun x => x ∈ sample m p ∧ p x) := by
  rw [sample]
  split
  · rename_i g
    exact count_le (j:=m) ⟨g.choose,fun i => ⟨List.mem_map_of_mem (fin_mem i),g.choose_spec.1 i⟩,
      g.choose_spec.2⟩ l
  · rename_i g
    exact count_mono (fun x u => ⟨contained (fun z => g (z m)) x u,u⟩) h

def group (v : X → Star C E) (c : C) (x) := (v x).src=c
def free (v : X → Star C E) (c d : C) (x) := (v x).src=d ∧ ¬(v x).asks c

def policies (v : X → Star C E) (cs : List C) :=
  cs.map (group v) ++ cs.flatMap fun c => cs.map (free v c)

def reserve (v : X → Star C E) (cs : List C) (m : Nat) :=
  distinct ((policies v cs).flatMap (sample (quota m)))

def capacity (k m : Nat) := (k+k*k)*quota m

theorem capacity_poly {p q} (h : Polynomial p) (g : Polynomial q) :
    Polynomial (fun n => capacity (p n) (q n)) :=
  .mul (.add h (.mul h h)) (.add (.mul (.const 6) g) (.const _))

theorem flat_le {B} (xs : List A) (f : A → List B) (n) (h : ∀ a, (f a).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem reserve_size (v : X → Star C E) (cs : List C) (m) :
    (reserve v cs m).length ≤ capacity cs.length m := by
  apply Nat.le_trans (distinct_length _)
  apply Nat.le_trans (flat_le _ _ (quota m) (fun p => sample_size p _))
  unfold capacity
  apply Nat.mul_le_mul_right
  rw [policies,List.length_append,List.length_map]
  exact Nat.add_le_add_left (flat_le _ _ _ (by simp)) _

structure Protected (v : X → Star C E) (b : List X) (m : Nat) : Prop where
  nodup : b.Nodup
  colour : ∀ x k, k ≤ quota m → Count k (group v (v x).src) →
      Count k (fun y => y ∈ b ∧ group v (v x).src y)
  spare : ∀ x i k, k ≤ m → Count k (free v (v x).src ((v x).dest i)) →
      Count k (fun y => y ∈ b ∧ free v (v x).src ((v x).dest i) y)

variable {v : X → Star C E} {one : C → Prop} {r : Reverse E}
theorem protect (h : Conditions v one m r) {cs} (u : ∀ x, (v x).src ∈ cs) :
    Protected v (reserve v cs m) m := by
  have ok {p} (e : p ∈ policies v cs) {k} (l : k ≤ quota m) (g : Count k p) :
      Count k (fun y => y ∈ reserve v cs m ∧ p y) :=
    count_mono (fun _ a => ⟨(mem_distinct ..).mpr
      (List.mem_flatMap.mpr ⟨p,e,a.1⟩),a.2⟩) (sample_enough l g)
  refine ⟨nodup _,fun x _ => ok (List.mem_append_left _ (List.mem_map_of_mem (u x))),?_⟩
  intro x i k l p
  obtain ⟨y,e⟩ := h.occurs x i
  have z := u y
  rw [e] at z
  apply ok _ (show k≤quota m by unfold quota; omega) p
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,u x,List.mem_map_of_mem (f:=free v (v x).src) z⟩)

end
end ModalDL.Graph
