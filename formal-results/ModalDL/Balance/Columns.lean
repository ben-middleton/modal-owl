import ModalDL.Balance.Pigeon

namespace ModalDL.Balance
open DL
variable {A : Type} {xs : List A} {u v : A → Nat} {p : A → Prop}

noncomputable section
open Classical

def choose (p : A → Prop) (xs : List A) := xs.filter fun x => decide (p x)
def sum (xs : List A) (w : A → Nat) (p : A → Prop) := total w (choose p xs)

@[simp] theorem mem_choose (a) : a ∈ choose p xs ↔ a ∈ xs ∧ p a := by simp [choose]

@[simp] theorem nil_sum (w : A → Nat) (p) : sum [] w p=0 := by simp [sum,choose]

theorem cons_sum (a : A) (xs w p) :
    sum (a::xs) w p=(if p a then w a else 0)+sum xs w p := by
  by_cases e : p a <;> simp [sum,choose,e]

theorem sum_bound {n} (h : ∀ a ∈ xs, u a ≤ n) : sum xs u p ≤ xs.length*n := by
  refine list_bound (List.length_filter_le ..) ?_
  exact fun a k => h a (mem_choose _ |>.mp k).1

theorem total_congr {u v : A → Nat} (h : ∀ a ∈ xs, u a=v a) :
    total u xs=total v xs := by
  unfold total
  rw [List.map_congr_left h]

theorem sum_eq {s t : A → Nat} (h : ∀ a ∈ xs, u a+v a=s a+t a) :
    sum xs u p+sum xs v p=sum xs s p+sum xs t p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h _ (List.mem_cons_self ..)
    have := ih fun x k => h x (List.mem_cons_of_mem _ k)
    simp only [cons_sum]; split <;> omega

theorem sum_mul (p : A → Prop) (n : Nat) (u : A → Nat) :
    sum xs (fun a => n*u a) p = n*sum xs u p := by
  induction xs <;> simp only [nil_sum,Nat.mul_zero,cons_sum, *,Nat.mul_add] <;> split <;> simp

theorem sum_keep {u : A → Nat} (p) : sum (choose (fun a => 0 < u a) xs) u p=sum xs u p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : 0<u x
    · have q : choose (fun a => 0<u a) (x::xs)=x::choose (fun a => 0<u a) xs := by
        simp [choose,e]
      rw [q,cons_sum,ih,cons_sum]
    · have q : choose (fun a => 0<u a) (x::xs)=choose (fun a => 0<u a) xs := by
        simp [choose,e]
      rw [q,ih,cons_sum]
      simp [show u x=0 by omega]

theorem shrink (q : A → Prop) {a : A} (h : a ∈ xs) (k : ¬q a) :
    (choose q xs).length < xs.length := by
  have e : (choose q xs).Sublist xs := List.filter_sublist
  refine Nat.lt_of_le_of_ne e.length_le ?_
  intro g
  have m : a ∈ choose q xs := (e.eq_of_length g).symm ▸ h
  exact k ((mem_choose _).mp m).2

theorem step_down (rows : List (A → Prop)) {w : A → Nat}
    (hu : ∀ a ∈ xs, u a ≤ 1)
    (eq : ∀ p ∈ rows, sum xs u p=sum xs v p)
    (diff : ∃ x ∈ xs, v x < u x) :
    ∃ ys z, ys.Sublist xs ∧ ys.length < xs.length ∧
      (∀ x ∈ ys, 0 < z x) ∧ ∀ p ∈ rows, sum ys z p=sum xs w p := by
  obtain ⟨a,⟨ha,da⟩,min⟩ := minimum (fun x => x ∈ xs ∧ v x < u x) w diff
  let z (x) := w x + w a*v x - w a*u x
  have e (x) (h : x ∈ xs) : z x + w a*u x = w x + w a*v x := by
    unfold z
    apply Nat.sub_add_cancel
    by_cases b : u x ≤ v x
    · exact Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_add_left ..)
    · have m := min x ⟨h,by omega⟩
      have k := hu x h
      rw [show u x=1 by omega,Nat.mul_one]
      omega
  have ua := hu a ha
  have za : z a=0 := by
    unfold z
    rw [show u a=1 by omega,show v a=0 by omega]; simp
  refine ⟨choose (fun x => 0<z x) xs,z,List.filter_sublist,shrink _ ha (by simp [za]),
    fun x k => ((mem_choose _).mp k).2,?_⟩
  intro p hp
  have k := sum_eq (p:=p) (u:=z) (v:=fun x => w a*u x) (s:=w) (t:=fun x => w a*v x) e
  rw [sum_mul,sum_mul,eq p hp] at k
  rw [sum_keep]; omega

end
end ModalDL.Balance
