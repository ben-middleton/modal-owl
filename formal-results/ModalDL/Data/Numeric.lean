import ModalDL.Verifier.Lists
import ModalDL.OWL.Upper

/-! An example with infinitely many literals. The values are natural
numbers, literal i denotes i, and named test i is the initial segment
through i. The signed tests may therefore impose open and closed
bounds, singletons and exclusions. -/
namespace ModalDL.Numeric
open DL Time Prog OWL Verifier Certificate Balance

def numbers : Directory where
  Val := Nat
  inhabited := ⟨0⟩
  literal i := i
  mem i v := v≤i

def directory : Directories := fun _ => numbers
def holds (j v : Nat) := Range.accepts numbers (Range.read j) v

theorem index_read (j : Nat) : (Range.read j).index=j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [Range.read]
    split
    · simp only [Range.index]; omega
    · split <;> simp only [Range.index] <;> omega

theorem describe (j v : Nat) :
    holds j v ↔ j=0 ∨ ∃ i, (j=3*i+1 ∧ v≤i) ∨ (j=3*i+2 ∧ ¬v≤i) ∨ (j=3*i+3 ∧ v=i) := by
  unfold holds
  constructor
  · have l := index_read j
    cases e : Range.read j with
    | all => rw [e] at l; exact fun _ => .inl l.symm
    | pos i => rw [e] at l; exact fun h => .inr ⟨i,.inl ⟨l.symm,h⟩⟩
    | outside i => rw [e] at l; exact fun h => .inr ⟨i,.inr (.inl ⟨l.symm,h⟩)⟩
    | point i => rw [e] at l; exact fun h => .inr ⟨i,.inr (.inr ⟨l.symm,h⟩)⟩
  · rintro (rfl|⟨i,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩)
    · trivial
    · rw [show 3*i+1=(Range.pos i).index by rfl,Range.read_index]; exact h
    · rw [show 3*i+2=(Range.outside i).index by rfl,Range.read_index]; exact h
    · rw [show 3*i+3=(Range.point i).index by rfl,Range.read_index]; exact h

def valid (p : Pattern) (v : Nat) :=
  ∀ a ∈ p, (holds a.1 v ↔ a.2=true)

theorem tail {p : Pattern} {u v w : Nat} (h : ∀ a ∈ p, a.1<u) (e : u≤v) (d : u≤w)
    (g : valid p v) : valid p w := by
  intro a ha
  rw [← g _ ha,describe,describe]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i; have := h a ha; omega

theorem limited {u k : Nat} {p : Pattern} (h : ∀ a ∈ p, a.1<u)
    (g : Count k (valid p)) :
    Count k (fun v => v ∈ List.range (u+k) ∧ valid p v) := by
  by_cases a : ∃ v, u≤v ∧ valid p v
  · obtain ⟨v,e,b⟩ := a
    refine ⟨fun i => u+i.val,fun i => ⟨List.mem_range.mpr (Nat.add_lt_add_left i.isLt _),tail h e (Nat.le_add_right ..) b⟩,?_⟩
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel eq)
  · apply count_mono _ g
    intro v e
    have l : ¬u≤v := fun w => a ⟨v,w,e⟩
    exact ⟨List.mem_range.mpr (by omega),e⟩

def key (r : Nat) (i : Prog) := bin .add (bin .mul (num 3) i) (num r)
def check (j v : Prog) :=
  eitherTrue (bothTrue (eq j (key 1 current)) (leq v current))
   (eitherTrue (bothTrue (eq j (key 2 current)) (negate (leq v current)))
     (bothTrue (eq j (key 3 current)) (eq v current)))

def named (pool j v : Prog) :=
  eitherTrue (eq j (num 0)) (anyIn pool (check (outer j) (outer v)))

variable {x : D} {a b c : Prog} {j v k : Nat}

theorem num_eq (h : a.run x=.num j) (g : b.run x=.num v) : Yes (eq a b) x (j=v) :=
  (equal h g).congr (by simp)

theorem specific (i : Nat) (h : a.run x=.num j) (g : b.run x=.num v) :
    Yes (check (outer a) (outer b)) (.pair x (.num i))
      ((j=3*i+1 ∧ v≤i) ∨ (j=3*i+2 ∧ ¬v≤i) ∨ (j=3*i+3 ∧ v=i)) :=
  ((num_eq (out h) rfl).and (le (out g) rfl)).or
    (((num_eq (out h) rfl).and (le (out g) rfl).not).or
      ((num_eq (out h) rfl).and (num_eq (out g) rfl)))

theorem named_eval (e : c.run x=.indices k) (h : a.run x=.num j)
    (g : b.run x=.num v) (l : j<k) : Yes (named c a b) x (holds j v) := by
  have r := some_ok (b:=check (outer a) (outer b)) (f:=D.num) (xs:=List.range k) e
    (P:=fun i => (j=3*i+1 ∧ v≤i) ∨ (j=3*i+2 ∧ ¬v≤i) ∨ (j=3*i+3 ∧ v=i))
    (fun i _ => specific i h g)
  apply ((num_eq h (run_num 0 x)).or r).congr
  rw [describe]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i; rw [List.mem_range]; omega

end ModalDL.Numeric
