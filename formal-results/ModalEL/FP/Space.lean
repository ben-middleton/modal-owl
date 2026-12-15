import ModalDL.Time.Wire

/-! Logspace metric reductions. Registers hold binary naturals. A program
can rescan either read-only input by index and append to a write-only
output. Loops bind their index at register 0 and have fixed nesting depth.
No instruction invokes an arbitrary Lean function. -/

namespace ModalEL.FP
open ModalDL.Time
abbrev Word := List Bool

namespace Log

def bits (n : Nat) := n.log2 + 1

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits
  by_cases e : a = 0
  · simp [e]
  have := (Nat.log2_lt (k := b.log2 + 1) e).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self)
  omega

inductive Op | add | mul | sub

def Op.eval : Op → Nat → Nat → Nat
  | .add => fun x y => x + y
  | .mul => fun x y => x * y
  | .sub => fun x y => x - y

theorem Op.width (op : Op) (a b : Nat) : bits (op.eval a b) ≤ bits a + bits b := by
  cases op with
  | add => unfold bits; have := D.log_sum a b; simp only [eval]; omega
  | mul => unfold bits; have := D.log_product a b; simp only [eval]; omega
  | sub => exact Nat.le_trans (bits_mono (Nat.sub_le a b)) (Nat.le_add_right ..)

inductive Term
  | const (k : Nat)
  | length
  | index (k : Nat)
  | binary (op : Op) (a b : Term)

namespace Term

instance : Add Term := ⟨.binary .add⟩
instance : Mul Term := ⟨.binary .mul⟩
instance : Sub Term := ⟨.binary .sub⟩

def eval (n : Nat) (r : List Nat) : Term → Nat
  | .const k => k
  | .length => n
  | .index i => r[i]?.getD 0
  | .binary op a b => op.eval (eval n r a) (eval n r b)

@[simp] theorem eval_add (n r) (a b : Term) :
    eval n r (a+b) = eval n r a + eval n r b := rfl
@[simp] theorem eval_mul (n r) (a b : Term) :
    eval n r (a*b) = eval n r a * eval n r b := rfl
@[simp] theorem eval_sub (n r) (a b : Term) :
    eval n r (a-b) = eval n r a - eval n r b := rfl

/-- Count a register for every intermediate result, including both operands. -/
def space (n : Nat) (r : List Nat) : Term → Nat
  | .binary op a b =>
    space n r a + space n r b + bits (op.eval (eval n r a) (eval n r b))
  | a => bits (eval n r a)

def factor : Term → Nat
  | .const k => bits k
  | .length | .index _ => 1
  | .binary _ a b => 2 * (factor a + factor b)

theorem bounded {n B : Nat} {r : List Nat} (hn : bits n ≤ B) (hr : ∀ i ∈ r, bits i ≤ B)
    (a : Term) : bits (eval n r a) ≤ space n r a ∧ space n r a ≤ factor a * B := by
  have one : 1 ≤ B := Nat.le_trans (by unfold bits; omega) hn
  induction a with
  | const k =>
    exact ⟨Nat.le_refl _, Nat.le_mul_of_pos_right _ one⟩
  | length => simp [space, eval, factor, hn]
  | index k =>
    simp only [space, eval, factor, Nat.one_mul, Nat.le_refl, true_and]
    cases h : r[k]? with
    | none => simpa [bits] using one
    | some i => exact hr i (List.mem_of_getElem? h)
  | binary op a b ia ib =>
    have w := Op.width op (eval n r a) (eval n r b)
    simp only [space, eval, factor, Nat.mul_assoc, Nat.add_mul]
    omega

/-- A numerical bound for fixed loop depth. In particular, subtraction
can only decrease the bound of its left operand. -/
def limit (n b : Nat) : Term → Nat
  | .const c => c
  | .length => n
  | .index _ => b
  | .binary .add x y => limit n b x + limit n b y
  | .binary .mul x y => limit n b x * limit n b y
  | .binary .sub x _ => limit n b x

theorem limit_poly (a : Term) {b : Nat → Nat} (h : ModalDL.Polynomial b) :
    ModalDL.Polynomial (fun n => a.limit n (b n)) := by
  induction a with
  | const c => exact .const c
  | length => exact .var
  | index _ => exact h
  | binary op _ _ ia ib =>
    cases op with
    | add => exact ia.add ib
    | mul => exact ia.mul ib
    | sub => exact ia

theorem value_le (a : Term) (n : Nat) {r : List Nat} {b : Nat} (h : ∀ j ∈ r, j ≤ b) :
    a.eval n r ≤ a.limit n b := by
  induction a with
  | const | length => exact Nat.le_refl _
  | index i =>
    rw [eval, limit]
    cases e : r[i]? with
    | none => exact Nat.zero_le _
    | some j => exact h j (List.mem_of_getElem? e)
  | binary op _ _ ia ib =>
    cases op with
    | add => exact Nat.add_le_add ia ib
    | mul => exact Nat.mul_le_mul ia ib
    | sub => exact Nat.le_trans (Nat.sub_le ..) ia

end Term

/-- A bounded loop emits its body for each index in increasing order.
The second input is the single answer available to a postprocessor. -/
inductive Stream
  | fixed (w : Word)
  | number (k : Term)
  | append (p q : Stream)
  | read (second : Bool) (i : Term) (zero one absent : Stream)
  | loop (n : Term) (body : Stream)

namespace Stream

instance : Append Stream := ⟨.append⟩

def run (x y : Word) (r : List Nat) : Stream → Word
  | .fixed w => w
  | .number k => (D.num (k.eval x.length r)).word
  | .append p q => run x y r p ++ run x y r q
  | .read second i z o a =>
    match (if second then y else x)[i.eval x.length r]? with
    | some false => run x y r z
    | some true => run x y r o
    | none => run x y r a
  | .loop n body => (List.range (n.eval x.length r)).flatMap fun i => run x y (i::r) body

@[simp] theorem run_append (x y r) (p q : Stream) :
    run x y r (p ++ q) = run x y r p ++ run x y r q := rfl

private def peak (f : Nat → Nat) (n : Nat) : Nat :=
  ((List.range n).map f).foldr max 0

private theorem peak_bound {f : Nat → Nat} {n b : Nat} (h : ∀ i < n, f i ≤ b) :
    peak f n ≤ b := by
  suffices ∀ l : List Nat, (∀ i ∈ l, f i ≤ b) → (l.map f).foldr max 0 ≤ b from
    this _ (fun i hi => h i (List.mem_range.mp hi))
  intro l
  induction l with
  | nil => exact fun _ => Nat.zero_le _
  | cons i l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.foldr_cons, Nat.max_le]
    exact fun ⟨head, tail⟩ => ⟨head, ih tail⟩

/-- Scratch space in bits for the interpreter, apart from finite control.
Arithmetic, writing a binary numeral or scanning to an index use at most
a constant multiple of the widths of the operands. A loop retains its
limit and counter while the body reuses scratch space between iterations. -/
def space (n : Nat) (r : List Nat) : Stream → Nat
  | .fixed _ => 0
  | .number k => 4 * k.space n r
  | .append p q => max (space n r p) (space n r q)
  | .read _ i z o a => 4 * i.space n r + max (space n r z) (max (space n r o) (space n r a))
  | .loop k body => 4 * k.space n r + peak (fun i => space n (i :: r) body) (k.eval n r)

def factor : Stream → Nat
  | .fixed _ => 0
  | .number k => 4 * k.factor
  | .append p q => p.factor + q.factor
  | .read _ i z o a => 4 * i.factor + z.factor + o.factor + a.factor
  | .loop k body => 4 * k.factor + body.factor * (1 + k.factor)

theorem bounded (p : Stream) {n B : Nat} (hn : bits n ≤ B) (r : List Nat)
    (hr : ∀ i ∈ r, bits i ≤ B) : p.space n r ≤ p.factor * B := by
  induction p generalizing B r with
  | fixed => simp [space, factor]
  | number k =>
    rw [space, factor, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Term.bounded hn hr k).2
  | append _ _ ih jh =>
    rw [space, factor, Nat.add_mul]
    exact Nat.max_le.mpr ⟨Nat.le_trans (ih hn r hr) (Nat.le_add_right ..),
      Nat.le_trans (jh hn r hr) (Nat.le_add_left ..)⟩
  | read _ i z o a hz ho ha =>
    have := (Term.bounded hn hr i).2
    have := hz hn r hr
    have := ho hn r hr
    have := ha hn r hr
    simp only [space, factor, Nat.add_mul, Nat.mul_assoc]
    omega
  | loop k body ih =>
    obtain ⟨width, tmp⟩ := Term.bounded hn hr k
    rw [space, factor, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ tmp) (peak_bound ?_)
    intro i hi
    apply ih
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · intro j hj
      rw [Nat.add_mul, Nat.one_mul]
      rcases List.mem_cons.mp hj with rfl | hj
      · have := bits_mono (Nat.le_of_lt hi)
        omega
      · exact Nat.le_trans (hr j hj) (Nat.le_add_right ..)

def print (p : Stream) (x y : Word) := p.run x y []

/-- The work bound holds on all inputs, including arbitrary second tapes.
Even when the second tape is long the program addresses it by counters
computed from the first tape's length. -/
theorem logspace (p : Stream) (x : Word) :
    p.space x.length [] ≤ p.factor * (x.length.log2 + 1) :=
  p.bounded (Nat.le_refl _) [] (by simp)

/-- Output length is bounded independently of the contents or length
of the second tape. Fixed machine tables cost a fixed number of bits. -/
def size (n b : Nat) : Stream → Nat
  | .fixed w => w.length
  | .number k => 4 * (1 + k.limit n b)
  | .append p q => size n b p + size n b q
  | .read _ _ z o a => size n b z + size n b o + size n b a
  | .loop k p => k.limit n b * size n (b + k.limit n b) p

private theorem size_poly (p : Stream) {b : Nat → Nat} (h : ModalDL.Polynomial b) :
    ModalDL.Polynomial (fun n => p.size n (b n)) := by
  induction p generalizing b with
  | fixed w => exact .const w.length
  | number k => exact .mul (.const 4) (.add (.const 1) (k.limit_poly h))
  | append _ _ ip iq => exact (ip h).add (iq h)
  | read _ _ _ _ _ iz io ia => exact ((iz h).add (io h)).add (ia h)
  | loop k _ ih => exact (k.limit_poly h).mul (ih (h.add (k.limit_poly h)))

private theorem flat_length (l : List Nat) (f : Nat → Word) {b} (h : ∀ i ∈ l, (f i).length ≤ b) :
    (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

private theorem run_size (p : Stream) (x y : Word) {b} {r} (h : ∀ j ∈ r, j ≤ b) :
    (p.run x y r).length ≤ p.size x.length b := by
  induction p generalizing b r with
  | fixed => exact Nat.le_refl _
  | number k =>
    refine Nat.le_trans (D.word_size _) (Nat.mul_le_mul_left 4 ?_)
    rw [D.mass]
    exact Nat.add_le_add_left (Nat.le_trans (Nat.log2_le_self _) (k.value_le _ h)) 1
  | append _ _ ip iq =>
    rw [run, List.length_append, size]
    exact Nat.add_le_add (ip h) (iq h)
  | read _ _ _ _ _ iz io ia =>
    have := iz h
    have := io h
    have := ia h
    rw [run, size]
    split <;> omega
  | loop k p ih =>
    have e := k.value_le x.length h
    rw [run, size]
    refine Nat.le_trans (flat_length _ _ ?_) (Nat.mul_le_mul_right _ (by
      rw [List.length_range]; exact e))
    intro i hi
    have := List.mem_range.mp hi
    apply ih
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · exact Nat.le_trans (h j hj) (Nat.le_add_right ..)

theorem output_polynomial (p : Stream) :
    ∃ q, ModalDL.Polynomial q ∧ ∀ x y, (p.print x y).length ≤ q x.length :=
  ⟨_, p.size_poly (.const 0), fun x y => p.run_size x y (by simp)⟩

end Stream

theorem polynomial {p : Nat → Nat} (hp : ModalDL.Polynomial p) :
    ∃ e : Term, ∀ n r, e.eval n r = p n := by
  induction hp with
  | var => exact ⟨.length, fun _ _ => rfl⟩
  | const k => exact ⟨.const k, fun _ _ => rfl⟩
  | add _ _ i j =>
    obtain ⟨a, h⟩ := i
    obtain ⟨b, g⟩ := j
    exact ⟨a + b, by simp [h, g]⟩
  | mul _ _ i j =>
    obtain ⟨a, h⟩ := i
    obtain ⟨b, g⟩ := j
    exact ⟨a * b, by simp [h, g]⟩

end Log
end ModalEL.FP
