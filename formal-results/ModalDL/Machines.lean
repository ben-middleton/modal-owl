import ModalDL.Automata

namespace ModalDL.Roles
open DL Target Address
variable {s : Sig} {m : Nat} {A : Type}

def originals (s : Sig) : List (Role s) :=
  [.top,.bot] ++ (List.finRange s.roles).map .fwd ++ (List.finRange s.roles).map .rev

def extras (s : Sig) (m : Nat) : List (Fresh s m) :=
  [.home] ++ (people s).map .spoke ++ (columns s.names m).map .step ++
    (List.finRange m).map .witness

def alphabet (s : Sig) (m : Nat) : List (Node s m) :=
  (originals s).map Node.base ++
    (.universal :: ((extras s m).map (fun a => .aux a false) ++
      (extras s m).map (fun a => .aux a true)))

@[simp] theorem mem_originals (r : Role s) : r ∈ originals s := by
  cases r <;> simp [originals]

@[simp] theorem mem_extras (r : Fresh s m) : r ∈ extras s m := by
  cases r <;> simp [extras]

@[simp] theorem mem_alphabet (r : Node s m) : r ∈ alphabet s m := by
  cases r with
  | aux a b => cases b <;> simp [alphabet]
  | _ => simp [alphabet]

def machines (R : Rules A) (M : A → NFA A) := ∀ a, (M a).correct R a

def volume (xs : List A) (M : A → NFA A) := total (fun a => (M a).size) xs

def lifted (M : Role s → NFA (Role s)) : Node s m → NFA (Node s m)
  | .base a => (M a).extend
  | .aux a b => .singleton (.aux a b)
  | .universal => .singleton .universal

theorem lift_correct {M : Role s → NFA (Role s)} {R} (g : machines R M) :
    machines (Extend (m:=m) R) (lifted M) := by
  intro r
  cases r with
  | base a => exact (M a).extend_correct (g a)
  | aux | universal =>
    intro u
    exact (NFA.singleton_language ..).trans (fresh_language _ (by intro x e; cases e) u).symm

theorem lift_volume (M : Role s → NFA (Role s)) :
    volume (alphabet s m) (lifted M) ≤
      3 * volume (originals s) M + (5 + (extras s m).length*5 + (extras s m).length*5) := by
  simp only [volume,alphabet,total_append,total_cons,total_map,lifted,NFA.singleton_size]
  apply Nat.add_le_add
  · exact total_dom _ _ (fun a _ => (M a).extend_size)
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add
      (total_bound _ (fun _ _ => Nat.le_refl 5))
      (total_bound _ (fun _ _ => Nat.le_refl 5))) _

theorem machines_bound (t : Input s) (M : Role s → NFA (Role s)) :
    volume (alphabet s (table t).length) (lifted M) ≤
      35 + 50*t.size + 3*volume (originals s) M := by
  refine Nat.le_trans (lift_volume M) ?_
  have w := t.sig_bound
  unfold Sig.size at w
  have := table_length t
  simp only [extras,people,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_finRange,Address.width]
  omega

theorem reduce_machines (t : Input s) {M : Role s → NFA (Role s)}
    (h : machines (source t.roles) M) : machines (target (reduce t)) (lifted M) := by
  rw [reduce,target_packed]
  exact lift_correct h

def sizeWith (l : Theory s m) (M : Node s m → NFA (Node s m)) :=
  s.size + m + cost l + volume (alphabet s m) M

def machineCost (n : Nat) := 2*n + output n + (35+53*n)

theorem machinePolynomial : Polynomial machineCost :=
  .add (.add (.mul (.const _) .var) outputPolynomial) (.add (.const _) (.mul (.const _) .var))

theorem reduce_with_size (t : Input s) (M : Role s → NFA (Role s)) :
    sizeWith (reduce t) (lifted M) ≤
      machineCost (t.size + volume (originals s) M) := by
  have l := t.sig_bound
  have i := table_length t
  have k := Nat.le_trans (reduce_size t)
    (outputPolynomial.mono (Nat.le_add_right t.size (volume (originals s) M)))
  have := machines_bound t M
  unfold sizeWith machineCost
  omega

end ModalDL.Roles
