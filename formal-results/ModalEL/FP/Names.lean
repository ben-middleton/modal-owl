import ModalEL.FP.Trace

/-! The signature starts with a common source followed by two names per
output position. All other names identify time-stamped machine facts.
Their identifiers use only addition and multiplication of binary indices. -/

namespace ModalEL.FP.Simulation
open ModalDL ModalDL.Transducer
variable (m : Device)

inductive Label
  | start
  | out (i : Nat) (b : Bool)
  | state (t : Nat) (q : m.Q)
  | cell (t i : Nat) (a : Option (Row m))

def pair (i j : Nat) := (i+j)*(i+j) + i

private theorem pair_lt {i j k l} (h : i+j < k+l) : pair i j < pair k l := by
  have := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at this
  unfold pair
  omega

theorem pair_inj {i j k l} (h : pair i j = pair k l) : i=k ∧ j=l := by
  have e : i+j = k+l := Nat.le_antisymm
    (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pair_lt a) h.symm))
    (Nat.le_of_not_gt (fun a => Nat.ne_of_lt (pair_lt a) h))
  rw [pair, pair, e] at h
  omega

noncomputable def code : Label m → Nat
  | .start => 0
  | .out i b => 1 + 4*i + b.toNat
  | .state t q => 3 + 4 * pair t (Finite.number q)
  | .cell t i a => 4 + 4 * pair t (pair i (Finite.number a))

theorem code_inj {x y : Label m} (e : code m x = code m y) : x = y := by
  cases x <;> cases y <;> simp only [code] at e <;> first | rfl | omega | skip
  case out.out i b j c => cases b <;> cases c <;> simp at e ⊢ <;> omega
  case out.state i b t q => have := b.toNat_le; omega
  case out.cell i b t j a => have := b.toNat_le; omega
  case state.out t q i b => have := b.toNat_le; omega
  case cell.out t j a i b => have := b.toNat_le; omega
  case state.state t q u r =>
    obtain ⟨rfl, e'⟩ := pair_inj (show pair t (Finite.number q) =
      pair u (Finite.number r) by omega)
    rw [Finite.inject e']
  case cell.cell t i a u j b =>
    obtain ⟨rfl, e'⟩ := pair_inj (show pair t (pair i (Finite.number a)) =
      pair u (pair j (Finite.number b)) by omega)
    obtain ⟨rfl, e''⟩ := pair_inj e'
    rw [Finite.inject e'']

variable {A B : Type}
open Classical in
noncomputable def inventory (A : Type) [Finite A] := DL.distinct (Finite.all A)

@[simp] theorem in_inventory [Finite A] (a : A) : a ∈ inventory A := by
  simp [inventory, DL.mem_distinct]

theorem unique_inventory (A : Type) [Finite A] : (inventory A).Nodup := by
  classical
  exact Balance.nodup _

def outputs (n : Nat) : List (Label m) :=
  (List.range n).flatMap fun i => [.out i false, .out i true]

noncomputable def states (t : Nat) :=
  (List.range (t+1)).flatMap fun u => (inventory m.Q).map (Label.state (m := m) u)

noncomputable def cells (t w : Nat) :=
  (List.range (t+1)).flatMap fun u => (List.range (w+2)).flatMap fun i =>
    (inventory (Option (Row m))).map (Label.cell (m := m) u i)

noncomputable def labels (n t : Nat) : List (Label m) :=
  .start :: (outputs m (capacity n t) ++ (states m t ++ cells m t (width n t)))

private theorem images {xs : List A} (h : xs.Nodup) {f : A → B}
    (inj : ∀ a b, f a = f b → a=b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun ne eq => ne (inj _ _ eq)))

private theorem blocks {f : Nat → List A} {n : Nat} (key : A → Nat)
    (h : ∀ i, (f i).Nodup) (hk : ∀ i, ∀ a ∈ f i, key a = i) :
    ((List.range n).flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => h i, List.nodup_range.imp ?_⟩
  intro i j ne a ha b hb eq
  subst b
  exact ne ((hk i a ha).symm.trans (hk j a hb))

private def pos : Label m → Nat
  | .out i _ | .cell _ i _ => i
  | _ => 0

private def time : Label m → Nat
  | .state t _ | .cell t _ _ => t
  | _ => 0

theorem unique (n t) : ((labels m n t).map (code m)).Nodup := by
  refine images ?_ (fun _ _ => code_inj m)
  have out : (outputs m (capacity n t)).Nodup := by
    apply blocks (pos m) <;> simp [pos]
  have st : (states m t).Nodup := by
    refine blocks (time m) (fun _ => images (unique_inventory _) ?_) ?_ <;> simp [time]
  have grid : (cells m t (width n t)).Nodup := by
    refine blocks (time m) (fun _ => blocks (pos m) (fun _ =>
      images (unique_inventory _) ?_) ?_) ?_ <;>
      (try simp only [List.forall_mem_flatMap, List.forall_mem_map]) <;> simp [time, pos]
  rw [labels, List.nodup_cons, List.Nodup, List.pairwise_append, List.pairwise_append]
  refine ⟨?_, out, ⟨st, grid, ?_⟩, ?_⟩
  · simp [outputs, states, cells, List.mem_flatMap]
  all_goals
    simp only [outputs, states, cells, List.forall_mem_flatMap, List.forall_mem_map,
      List.forall_mem_cons, List.forall_mem_append]
    simp

theorem declared (n t) (x : Label m) : x ∈ labels m n t ↔
    match x with
    | .start => True
    | .out i _ => i < capacity n t
    | .state u _ => u ≤ t
    | .cell u i _ => u ≤ t ∧ i ≤ width n t + 1 := by
  cases x with
  | out i b => cases b <;> simp [labels, outputs, states, cells, List.mem_flatMap]
  | _ => simp [labels, outputs, states, cells, List.mem_flatMap, Nat.lt_succ_iff]

end ModalEL.FP.Simulation
