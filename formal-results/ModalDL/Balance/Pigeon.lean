import ModalDL.Polynomial
import ModalDL.Counting

/-! Finite pigeonhole arguments used for small supports and small
multiplicities. The rows need not be distinct. -/
namespace ModalDL.Balance
open DL
variable {A : Type}

theorem minimum (p : A → Prop) (c : A → Nat) (h : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → c x ≤ c y := by
  suffices k : ∀ n, (∃ x, p x ∧ c x=n) → ∃ x, p x ∧ ∀ y, p y → c x ≤ c y by
    obtain ⟨x,hx⟩ := h
    exact k (c x) ⟨x,hx,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨x,hx,e⟩
    by_cases g : ∃ y, p y ∧ c y < n
    · obtain ⟨y,hy,k⟩ := g
      exact ih (c y) k ⟨y,hy,rfl⟩
    refine ⟨x,hx,fun y hy => ?_⟩
    rw [e]
    exact Nat.le_of_not_lt (fun a => g ⟨y,hy,a⟩)

theorem card {m : Nat} (f : Fin m → A) (xs : List A)
    (h : ∀ i, f i ∈ xs) (inj : ∀ i j, f i = f j → i=j) : m ≤ xs.length := by
  classical
  let k (i) : Fin xs.length := ⟨xs.idxOf (f i),List.idxOf_lt_length (h i)⟩
  exact fin_bound k fun i j e => inj _ _
    ((at_idx (h i)).symm.trans ((congrArg xs.get e).trans (at_idx (h j))))

def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range k).flatMap fun i => (words k n).map (i :: ·)

theorem word_count (k n) : (words k n).length = k^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp [words,List.length_flatMap,Function.comp_def,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

theorem word_mem (xs : List A) (f : A → Nat) {k} (h : ∀ x ∈ xs, f x < k) :
    xs.map f ∈ words k xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a l ih =>
    rw [List.length_cons,words,List.map_cons]
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (h _ (List.mem_cons_self ..)),
      List.mem_map.mpr ⟨_,ih (fun x e => h _ (List.mem_cons_of_mem _ e)),rfl⟩⟩

theorem box (rows : List A) {n k} (f : Fin n → A → Nat)
    (h : ∀ i x, x ∈ rows → f i x < k)
    (inj : ∀ i j, (∀ x ∈ rows, f i x = f j x) → i=j) :
    n ≤ k^rows.length := by
  rw [← word_count]
  refine card (fun i => rows.map (f i)) _ (fun i => word_mem rows _ (h i)) ?_
  exact fun i j e => inj i j (List.map_inj_left.mp e)

theorem quadratic (k : Nat) : (k+1)*(k+1) ≤ 4*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases z : k<2
    · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
    have z := Nat.le_of_not_lt z
    have p := Nat.mul_le_mul z z
    rw [Nat.pow_succ,← Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at ih ⊢
    omega

theorem narrow {n d} (h : 2^n ≤ (n+1)^d) : n ≤ 8*d*d := by
  let k := (n+1).log2+1
  have e : n+1 ≤ 2^k := Nat.le_of_lt Nat.lt_log2_self
  have l : n ≤ k*d := by
    have b := Nat.le_trans h (Nat.pow_le_pow_left e d)
    rw [← Nat.pow_mul] at b
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  by_cases p : n=0
  · simp [p]
  have b : k*k ≤ 8*n := Nat.le_trans (quadratic _) (by
    have := Nat.log2_self_le (show n+1 ≠ 0 by omega); omega)
  have u := Nat.le_trans (Nat.mul_le_mul l l) (show k*d*(k*d) ≤ 8*d*d*n by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_right (d*d) b)
  exact Nat.le_of_mul_le_mul_right u (by omega)

end ModalDL.Balance
