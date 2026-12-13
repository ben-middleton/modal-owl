import ModalDL.Lower

/-! Disjoint finite vocabularies for a batch. The only shared
individual is an additional query name which no component uses.
Different input signatures require no padding of the given concepts. -/
namespace ModalDL.Lower
open DL Roles

structure Batch where
  count : Nat
  item : Fin count → Seed

namespace Batch
variable (b : Batch)

def size := 1 + total (fun i => (b.item i).size) (List.finRange b.count)

def valid := ∀ i, (b.item i).valid

theorem item_bound (i) : (b.item i).size ≤ b.size :=
  add_left (total_member (fun i => (b.item i).size) (fin_mem i))

theorem sig_bound (i) : (b.item i).sig.size ≤ b.size := by
  have h := b.item_bound i
  unfold Seed.size at h
  omega

theorem count_bound : b.count ≤ b.size := by
  have h := total_length (fun i => (b.item i).size) (xs:=List.finRange b.count)
    (fun i => by simp only [Seed.size,Sig.size]; omega)
  rw [List.length_finRange] at h
  exact add_left h

def width := total (fun i => (b.item i).sig.names+(b.item i).sig.roles) (List.finRange b.count)

theorem width_bound : b.width ≤ b.size := by
  have h : b.width ≤ 1*total (fun i => (b.item i).size) (List.finRange b.count) :=
    total_dom _ _ (fun i _ => by simp only [Seed.size,Sig.size,Nat.one_mul]; omega)
  unfold size; omega

theorem width_covers (i) : (b.item i).sig.names+(b.item i).sig.roles ≤ b.width :=
  total_member (fun i => (b.item i).sig.names+(b.item i).sig.roles) (fin_mem i)

def sig : Sig := ⟨b.width*b.count+1,0,b.width*b.count,0⟩

def code (i : Fin b.count) (x : Nat) := i.val + x*b.count

theorem code_block (i j : Fin b.count) (x y) (h : b.code i x = b.code j y) : i = j := by
  have k := congrArg (· % b.count) h
  simp only [code,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at k
  exact Fin.ext k

theorem code_inj (i : Fin b.count) (x y) (h : b.code i x = b.code i y) : x = y :=
  Nat.mul_right_cancel (Nat.zero_lt_of_lt i.isLt) (Nat.add_left_cancel h)

theorem code_lt (i : Fin b.count) (x : Nat) : b.code i x < (x+1)*b.count := by
  rw [code,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_lt_add_left i.isLt _

theorem addr (i : Fin b.count) (x : Nat) (h : x < b.width) : b.code i x < b.width*b.count :=
  Nat.lt_of_lt_of_le (b.code_lt ..) (Nat.mul_le_mul_right _ h)

def yes (i : Fin b.count) := b.code i 0
def no (i : Fin b.count) := b.code i 1
def privateName (i : Fin b.count) (x : Nat) := b.code i (x+2)
def ask : Fin b.sig.names := Fin.last _

def symbols (i : Fin b.count) : Map (b.item i).sig b.sig where
  person := fun a => ⟨b.code i a.val,Nat.lt_succ_of_lt (b.addr _ _ (by
    have h := b.width_covers i; omega))⟩
  atom := b.privateName i
  prop := fun a => ⟨b.code i a.val,b.addr _ _ (by
    have h := b.width_covers i; omega)⟩

theorem role_block (i j) (x : R (b.item i).sig) (y : R (b.item j).sig)
    (e : (b.symbols i).prop x = (b.symbols j).prop y) : i = j :=
  b.code_block _ _ x.val y.val (congrArg Fin.val e)

theorem role_inj (i) (x y : R (b.item i).sig)
    (e : (b.symbols i).prop x = (b.symbols i).prop y) : x = y :=
  Fin.ext (b.code_inj _ _ _ (congrArg Fin.val e))

def G (i : Fin b.count) : Expr b.sig := .atom (b.yes i)
def H (i : Fin b.count) : Expr b.sig := .atom (b.no i)

def guarded (i) (p : Concept (b.item i).sig × Concept (b.item i).sig) :
    Expr b.sig × Expr b.sig :=
  (.conj (b.G i) ((b.symbols i).embed p.1),(b.symbols i).embed p.2)

def gates (i : Fin b.count) : List (Expr b.sig × Expr b.sig) :=
  [(b.G i,.only .top (b.G i)),
   (b.G i,.ex .top (.conj (b.G i) ((b.symbols i).embed (b.item i).goal))),
   (b.H i,.neg (b.G i)),(.neg (b.G i),b.H i)] ++
  (b.item i).sub.map (b.guarded i)

def rules (i) := (b.item i).roles.map (renameLaw (v:=b.sig) (b.symbols i).prop)

def ontology : Ontology b.sig where
  input := {
    roles := (List.finRange b.count).flatMap b.rules
    sub := (List.finRange b.count).flatMap b.gates
  }
  noGoal := rfl

def force (i : Fin b.count) : Ontology b.sig :=
  ⟨b.ontology.actual (.conj (.nom (.inl b.ask)) (b.G i)),rfl⟩

def names := (List.finRange b.count).map b.yes ++ (List.finRange b.count).map b.no

theorem in_gates (i p) (g : p ∈ b.gates i) : p ∈ b.ontology.input.sub :=
  List.mem_flatMap.mpr ⟨i,fin_mem _,g⟩

theorem in_rules (i r) (g : r ∈ b.rules i) : r ∈ b.ontology.input.roles :=
  List.mem_flatMap.mpr ⟨i,fin_mem _,g⟩

end Batch
end ModalDL.Lower
