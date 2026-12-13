import ModalDL.Polynomial

/-! Binary natural numbers and ordered pairs. Lists end in the atom
zero. Constructor tags, symbols and child pointers are all explicit.
Mass is the length of a prefix code with unary length delimiters for
numbers, up to a constant factor. -/
namespace ModalDL.Time
open DL

inductive D
  | num (x : Nat)
  | pair (x y : D)
deriving DecidableEq, Repr

namespace D
variable {I A B : Type}

def mass : D → Nat
  | num n => 1 + n.log2
  | pair x y => 1+x.mass+y.mass

theorem pos (x : D) : 0 < x.mass := by cases x <;> simp only [mass] <;> omega

def left : D → D | pair x _ => x | _ => num 0
def right : D → D | pair _ y => y | _ => num 0
def nat : D → Nat | num i => i | _ => 0

@[simp] theorem fst (x y) : (pair x y).left = x := rfl
@[simp] theorem snd (x y) : (pair x y).right = y := rfl
@[simp] theorem number (n) : (num n).nat = n := rfl
@[simp] theorem zero : (num 0).mass = 1 := by simp [mass]

theorem left_le (x : D) : x.left.mass ≤ x.mass := by cases x <;> simp [mass,left] <;> omega
theorem right_le (x : D) : x.right.mass ≤ x.mass := by cases x <;> simp [mass,right] <;> omega
theorem nat_le (x : D) : x.nat.log2 ≤ x.mass := by cases x <;> simp [mass,nat] <;> omega

def seq (f : A → D) : List A → D
  | [] => num 0
  | x::xs => pair (f x) (seq f xs)

def list : D → List D
  | num _ => []
  | pair x y => x::y.list

@[simp] theorem list_seq (f : A → D) (xs) : (seq f xs).list = xs.map f := by
  induction xs <;> simp [list,seq, *]

theorem seq_map (f : B → D) (g : A → B) (xs) :
    seq f (xs.map g) = seq (fun x => f (g x)) xs := by
  induction xs <;> simp [seq, *]

theorem seq_id (f : A → D) (xs) : seq id (xs.map f) = seq f xs := seq_map ..

theorem seq_mass (f : A → D) (xs) :
    (seq f xs).mass = 1 + xs.length + total (fun x => (f x).mass) xs := by
  induction xs with
  | nil => simp [seq]
  | cons a xs ih =>
    rw [seq,mass,ih,List.length_cons,total_cons]; omega

theorem seq_length (f : A → D) (xs) : xs.length ≤ (seq f xs).mass := by
  rw [seq_mass]; omega

theorem seq_member (f : A → D) {a xs} (h : a ∈ xs) : (f a).mass ≤ (seq f xs).mass := by
  rw [seq_mass]
  exact add_left (total_member (fun x => (f x).mass) h)

theorem seq_append (f : A → D) (xs ys) :
    (seq f (xs++ys)).mass + 1 = (seq f xs).mass + (seq f ys).mass := by
  rw [seq_mass,seq_mass,seq_mass,List.length_append,total_append]; omega

theorem normalize (x : D) : (seq id x.list).mass ≤ x.mass := by
  induction x with
  | num n => simp [list,seq,mass]
  | pair x y _ ih => simp [list,seq,mass,ih]

theorem length_le (x : D) : x.list.length ≤ x.mass :=
  Nat.le_trans (seq_length id x.list) (normalize x)

theorem item_le {a x : D} (h : a ∈ x.list) : a.mass ≤ x.mass :=
  Nat.le_trans (seq_member id h) (normalize x)

theorem seq_bound (f : A → D) {xs} {n b : Nat} (len : xs.length ≤ n)
    (h : ∀ a ∈ xs, (f a).mass ≤ b) : (seq f xs).mass ≤ 1+n+n*b := by
  rw [seq_mass]
  exact Nat.add_le_add (Nat.add_le_add_left len _) (list_bound len h)

def node (head a b : D) := pair head (pair a b)
def tag (k : Nat) (payload : D := num 0) := pair (num k) payload

theorem log_product (a b : Nat) : (a*b).log2 ≤ a.log2+1+b.log2 := by
  by_cases g : a*b = 0
  · rw [g]; simp
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt g,Nat.succ_eq_add_one,Nat.add_assoc (a.log2+1) b.log2 1,Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self

theorem log_sum (a b : Nat) : (a+b).log2 ≤ a.log2+1+b.log2 := by
  by_cases g : a+b = 0
  · rw [g]; simp
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt g,Nat.pow_succ]
  have x := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=a))
    (Nat.pow_le_pow_right (j:=a.log2+1+b.log2) (by decide : 0<2) (by omega))
  have y := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=b))
    (Nat.pow_le_pow_right (j:=a.log2+1+b.log2) (by decide : 0<2) (by omega))
  omega

end D
end ModalDL.Time
