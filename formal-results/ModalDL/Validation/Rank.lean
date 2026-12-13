import ModalDL.Validation.Graph

/-! The number of predecessors in the dependency graph is a canonical
rank. A strict increase in any legal ranking forbids a return path, so
the predecessor set must strictly increase on that edge. -/
namespace ModalDL.Validation
open DL Roles Regex
variable {A : Type} {g : Grammar A} {inv : A → A} {p : A → Nat}

theorem body_le (o : Ordered inv g.rule p) {a r w} (k : g.rule r w) (e : a∈w) :
    p a ≤ p r := by
  cases o.form _ _ k with
  | strict h => exact Nat.le_of_lt (h _ e)
  | left eq l =>
    rcases List.mem_cons.mp e with rfl|h
    · exact Nat.le_of_eq (eq.eq_rank o)
    · exact Nat.le_of_lt (l _ h)
  | right eq l =>
    rcases List.mem_append.mp e with h|h
    · exact Nat.le_of_lt (l _ h)
    · obtain rfl := List.mem_singleton.mp h
      exact Nat.le_of_eq (eq.eq_rank o)
  | trans u v =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact Nat.le_of_eq (u.eq_rank o)
    · exact Nat.le_of_eq (v.eq_rank o)

theorem below_le (o : Ordered inv g.rule p) {a b} (h : Below g inv a b) : p a ≤ p b := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ e ih =>
    apply Nat.le_trans ih
    rcases (dependency ..).mp e with rfl|⟨w,k,y⟩
    · exact Nat.le_of_eq (o.inverse _).symm
    · exact body_le o k y

variable [DecidableEq A]

def weight (t : Table A) (a b : A) := if t.contains (b,a) then 1 else 0
def rankOf (xs : List A) (t : Table A) (a : A) := total (weight t a) xs

theorem weight_le {a b} (h : Up g.rule a b) (x) :
    weight (paths g) a x ≤ weight (paths g) b x := by
  simp only [weight,entry]
  split
  · rename_i e
    rw [if_pos ((entry ..).mpr (((entry ..).mp e).trans h))]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem rank_le {a b} (h : Up g.rule a b) (xs) :
    rankOf xs (paths g) a ≤ rankOf xs (paths g) b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [rankOf,total_cons]
    exact Nat.add_le_add (weight_le h _) ih

theorem rank_lt {a b} (h : Up g.rule a b) (z : ¬Up g.rule b a) {xs} (v : b∈xs) :
    rankOf xs (paths g) a < rankOf xs (paths g) b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [rankOf,total_cons]
    rcases List.mem_cons.mp v with rfl|v
    · apply Nat.add_lt_add_of_lt_of_le _ (rank_le h _)
      unfold weight
      rw [if_neg (mt (entry ..).mp z),if_pos ((entry ..).mpr (Up.refl _))]
      decide
    · exact Nat.add_lt_add_of_le_of_lt (weight_le h _) (ih v)

def rank (g : Grammar A) (inv : A → A) :=
  rankOf g.alphabet (paths (dependencies g inv))

theorem normal (o : Ordered inv g.rule p) {r w} (k : g.rule r w) :
    Shape g.rule (rank g inv) r w := by
  have less (a) (v : a ∈ w) (h : p a < p r) : rank g inv a < rank g inv r :=
    rank_lt (from_body g inv k v) (fun e => Nat.not_le_of_lt h (below_le o e)) (g.includes r)
  cases o.form r w k with
  | strict h => exact .strict (fun a v => less a v (h _ v))
  | left eq h =>
    exact .left eq (fun a v => less a (List.mem_cons_of_mem _ v) (h a v))
  | right eq h =>
    exact .right eq (fun a v => less a (List.mem_append_left _ v) (h a v))
  | trans e u => exact .trans e u

theorem regular (g : Grammar A) (inv : A → A) (h : ∀ a, inv (inv a) = a) :
    Regular inv g.rule ↔ ∀ r w, g.rule r w → Shape g.rule (rank g inv) r w := by
  constructor
  · exact fun ⟨_,o⟩ _ _ => normal o
  · intro z
    exact ⟨rank g inv,fun a => Nat.le_antisymm (rank_le (inverse_back g inv h a) _)
      (rank_le (inverse g inv a) _),fun a b k =>
      rank_le (from_body g inv k (List.mem_singleton_self a)) _,z⟩

end ModalDL.Validation
