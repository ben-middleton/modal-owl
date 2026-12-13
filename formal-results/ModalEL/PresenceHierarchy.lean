import ModalEL.PresenceProfile

/-! Reuse the same decoded literals across the entire public hierarchy.
The classifier obtains a fresh private slot alphabet for each test. -/
namespace ModalEL.Presence
variable {v : Vocabulary}

def withSlots (d : DataMap (v.sig 0)) (n : Nat) : DataMap (v.sig n) :=
  ⟨d.Val,d.tag,d.lit,d.lit_inj,d.spare,d.spare_tag,d.spare_inj,d.spare_fresh⟩

abbrev Oracle (v : Vocabulary) := ∀ n, List (Ax (v.sig n)) → Bool

variable (ks : List (OWLAxiom v))

def pair (a b : Nat) : OWLSource v := ⟨ks,.atom a,.atom b⟩

def source (a b : Nat) := Pointed.translate (compile (pair ks a b)) .necessary

def checkPair (oracle : Oracle v) (a b : Nat) :=
  (source ks a b).decideSubsumption (oracle _ ∘ SingleAlphabet.exportQuery)

def hierarchy (ids : List Nat) (oracle : Oracle v) :=
  (cross ids ids Prod.mk).filter fun (a,b) => (checkPair ks oracle a b).1

def valid (d : DataMap (v.sig 0)) (oracle : Oracle v) (a b : Nat) :=
  let src := source ks a b
  ∀ fs : List (Fact (Slots src.table)), fs.length ≤ factCount (Slots src.table) →
    ∀ k q, q ∈ (requestsFor src.compile fs k).queries →
      (oracle _ (SingleAlphabet.exportQuery q) = true ↔
        Consistent (withSlots d _) (SingleAlphabet.exportQuery q))

theorem hierarchy_correct (rigid : v.flexible = 0) (ids : List Nat) (d : DataMap (v.sig 0)) {oracle}
    (ok : ∀ a ∈ ids, ∀ b ∈ ids, valid ks d oracle a b) (a b) :
    (a,b) ∈ hierarchy ks ids oracle ↔ a ∈ ids ∧ b ∈ ids ∧
      Entails (pair ks a b) .necessary (withSlots d (source ks a b).table.length) := by
  have correct (ha : a ∈ ids) (hb : b ∈ ids) :=
    (verification (source ks a b) (withSlots d _) (SingleAlphabet.correct_on_queries _ _
      (oracle _) (ok a ha b hb))).trans (translation_correct _ rigid .necessary _).symm
  simp only [hierarchy,List.mem_filter,mem_cross,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,ha,_,hb,rfl,rfl⟩,yes⟩
    exact ⟨ha,hb,(correct ha hb).mp yes⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨a,ha,b,hb,rfl,rfl⟩,(correct ha hb).mpr h⟩

def hierarchyCalls (ids : List Nat) (oracle : Oracle v) :=
  ((cross ids ids Prod.mk).map fun (a,b) => (checkPair ks oracle a b).2).sum

theorem hierarchy_calls_bound (ids oracle) (m : Nat)
    (upper : ∀ a ∈ ids, ∀ b ∈ ids, (source ks a b).table.length ≤ m) :
    let s := v.sig m
    hierarchyCalls ks ids oracle ≤ ids.length^2 * ((factCount s)^2 * testCount s) := by
  unfold hierarchyCalls
  rw [Nat.pow_two ids.length,←length_cross ids ids Prod.mk]
  apply sum_bound
  rintro ⟨a,b⟩ h
  obtain ⟨_,ha,_,hb,rfl,rfl⟩ := mem_cross.mp h
  have n := upper _ ha _ hb
  have children := Nat.mul_le_mul_right (1+v.rigid) n
  have tests := Nat.add_le_add_left children 1
  have rows := Nat.add_le_add (Nat.add_le_add_right n v.rigid) (Nat.mul_le_mul_right v.rigid n)
  have facts := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left tests 1)
    (v.rigid*v.rigid)) (Nat.mul_le_mul children rows)
  exact Nat.le_trans (classifyPair_calls _ _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left facts _) tests)

theorem hierarchy_polynomial (ids oracle) :
    let s := v.sig (sourceBudget (pair ks 0 0).nodes)
    hierarchyCalls ks ids oracle ≤ ids.length^2 * ((factCount s)^2 * testCount s) := by
  apply hierarchy_calls_bound
  intro a _ b _
  exact Nat.le_trans (table_bound (source ks a b)) (translation_bound (pair ks a b) .necessary)

end ModalEL.Presence
