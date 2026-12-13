import ModalDL.Regex.Exact

namespace ModalDL.Regex.Grammar
open DL Roles
variable {A : Type} {p : A → Nat}

def height (xs : List A) (p : A → Nat) (a : A) :=
  total (fun b => if p b < p a then 1 else 0) xs

theorem height_mono {xs : List A} {a b} (h : p a ≤ p b) :
    height xs p a ≤ height xs p b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [height,height,total_cons,total_cons]
    exact Nat.add_le_add (by split <;> split <;> omega) ih

theorem height_lt {xs : List A} {a b} (h : p a < p b) (m : a ∈ xs) :
    height xs p a < height xs p b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [height,height,total_cons,total_cons]
    rcases List.mem_cons.mp m with rfl|k
    · rw [if_pos h,if_neg (Nat.lt_irrefl _)]
      exact Nat.add_lt_add_of_lt_of_le (by decide) (height_mono (Nat.le_of_lt h))
    · exact Nat.add_lt_add_of_le_of_lt (by split <;> split <;> omega) (ih k)

theorem height_bound (xs : List A) (a) : height xs p a ≤ xs.length := by
  unfold height
  refine Nat.le_trans (total_bound _ (c:=1) ?_) (Nat.le_of_eq (Nat.mul_one _))
  intro x _; split <;> decide

variable (g : Grammar A) {inv : A → A}

theorem compress (ord : Ordered inv g.rule p) : Ordered inv g.rule (height g.alphabet p) := by
  have down {a xs} (v : Lower p a xs) : Lower (height g.alphabet p) a xs :=
    fun x e => height_lt (v _ e) (g.includes _)
  constructor
  · intro a
    simp [height,ord.inverse]
  · exact fun a b e => height_mono (ord.unit a b e)
  · intro a w e
    cases ord.form a w e with
    | strict h => exact .strict (down h)
    | left eq h => exact .left eq (down h)
    | right eq h => exact .right eq (down h)
    | trans h k => exact .trans h k

variable [DecidableEq A]

def machines (a : A) := (g.build (g.alphabet.length+1) a).machine

theorem correct (h : Regular inv g.rule) (a : A) : (g.machines a).correct g.rule a := by
  obtain ⟨p,ord⟩ := h
  exact g.exact_at (g.compress ord) a _ (Nat.lt_succ_of_le (height_bound g.alphabet a))

end ModalDL.Regex.Grammar
