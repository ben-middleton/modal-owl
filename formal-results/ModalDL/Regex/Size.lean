import ModalDL.Regex.Height
import ModalDL.Machines

namespace ModalDL.Regex.Grammar
open DL Roles
variable {A : Type} [DecidableEq A] (g : Grammar A)

theorem words_count (a) : (g.words a).length ≤ g.weight := by
  rw [words,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) g.num

theorem words_width (a) : ∀ w ∈ g.words a, List.length w ≤ g.weight := by
  intro w hw
  obtain ⟨_,_,h⟩ := (g.mem_words ..).mp hw
  exact g.bound h

theorem letters_bound (a) : (g.letters a).length ≤ g.weight := by
  rw [letters]
  exact Nat.le_trans (List.length_filter_le ..) (by unfold weight; omega)

def listBound (n k : Nat) := 1+n+n*(1+n+n*k)
def factor (n : Nat) := 20+16*n+12*(n*n)
def exponent (n : Nat) := factor n * n

theorem factor_poly : Polynomial factor :=
  .add (.add (.const _) (.mul (.const _) .var))
    (.mul (.const _) (.mul .var .var))

theorem exponent_poly : Polynomial exponent := .mul factor_poly .var

theorem word_list {z : A → E A} {k} (h : ∀ r, (z r).size ≤ k) {a}
    (xs : List (List A)) (f : List A → List A) (l : xs.length ≤ (g.words a).length)
    (inw : ∀ x ∈ xs, x ∈ g.words a) (w : ∀ x, (f x).length ≤ x.length) :
    (E.union (xs.map fun u => E.word z (f u))).size ≤ listBound g.weight k := by
  have c := Nat.le_trans l (g.words_count a)
  rw [E.union_size,List.length_map,listBound]
  refine Nat.add_le_add (by omega) (map_bound c ?_)
  intro x hx
  rw [E.word_size]
  have a := Nat.le_trans (w x) (g.words_width a x (inw x hx))
  exact Nat.add_le_add (by omega) (list_bound a (fun r _ => h r))

theorem next_bound {z : A → E A} {k} (h : ∀ r, (z r).size ≤ k) (p : 1 ≤ k) (a) :
    (g.next z a).size ≤ factor g.weight * k := by
  have l : (g.heads z a).size ≤ listBound g.weight k :=
    g.word_list h _ List.dropLast (List.length_filter_le ..)
      (fun _ h => (List.mem_filter.mp h).1) (by simp)
  have r : (g.tails z a).size ≤ listBound g.weight k :=
    g.word_list h _ List.tail (List.length_filter_le ..)
      (fun _ h => (List.mem_filter.mp h).1) (by simp)
  have d : (g.base z a).size ≤ 1+(1+g.weight+g.weight*1)+listBound g.weight k := by
    rw [base,E.size,E.union_size,List.length_map]
    have e := g.letters_bound a
    refine Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add ?_ (map_bound e ?_)) _) ?_
    · omega
    · intro x _; exact Nat.le_refl _
    · exact g.word_list h (a:=a) _ id (Nat.le_refl _) (fun _ => id) (fun _ => Nat.le_refl _)
  have s := close_size (g.heads z a) (g.base z a) (g.tails z a) (g.transitive a)
  refine Nat.le_trans s ?_
  have v := Nat.le_mul_of_pos_right g.weight p
  have q := Nat.le_mul_of_pos_right (g.weight*g.weight) p
  simp only [listBound,factor,Nat.add_mul,Nat.mul_add,Nat.mul_one,
    ← Nat.mul_assoc] at l d r ⊢
  rw [Nat.mul_assoc 16,Nat.mul_assoc 12 g.weight g.weight,Nat.mul_assoc 12]
  omega

theorem build_size (depth a) :
    (g.build depth a).size ≤ 2^(factor g.weight*depth) := by
  induction depth generalizing a with
  | zero => simp [build,E.size]
  | succ n ih =>
    rw [build,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans (g.next_bound ih (Nat.two_pow_pos _) _)
      (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self)))

theorem single_machine (a : A) :
    (g.machines a).size ≤ 14 * 2^(exponent g.weight) :=
  Nat.le_trans (E.machine_bound _) (Nat.mul_le_mul_left _ (Nat.le_trans
    (g.build_size _ _) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by unfold weight; omega)))))

theorem volume_bound :
    volume g.alphabet g.machines ≤ 2^(4+g.weight+exponent g.weight) := by
  have a : g.alphabet.length ≤ 2^g.weight :=
    Nat.le_trans (by unfold weight; omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=g.weight)))
  rw [Nat.pow_add,Nat.pow_add]
  have b := list_bound (w:=fun x => (g.machines x).size) a (fun x _ => g.single_machine x)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 14] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end ModalDL.Regex.Grammar
