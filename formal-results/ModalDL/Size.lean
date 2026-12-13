import ModalDL.Ordinary

/-!
Size is measured on decoded indexed syntax. Symbol references use a
single node, literals and datatypes refer to their shared range directory.
Counts are charged their binary width, even with succinct input. A bit
encoding of the directory indices adds at most a polynomial factor.
-/

namespace ModalDL.DL
variable {s : Sig} {m : Nat} {A M X Y : Type}

def total (w : X → Nat) (xs : List X) := (xs.map w).sum

@[simp] theorem total_nil (w : X → Nat) : total w [] = 0 := rfl
@[simp] theorem total_cons (w : X → Nat) (x) (xs) :
    total w (x :: xs) = w x + total w xs := by simp [total]

@[simp] theorem total_append (w : X → Nat) (xs ys) :
    total w (xs ++ ys) = total w xs + total w ys := by
  induction xs <;> simp [Nat.add_assoc, *]

theorem add_left {a b c : Nat} (h : a ≤ b) : a ≤ c + b := Nat.le_trans h (Nat.le_add_left ..)

theorem total_map (v : Y → Nat) (f : X → Y) (xs) :
    total v (xs.map f) = total (fun x => v (f x)) xs := by simp [total,Function.comp_def]

theorem total_member (w : X → Nat) {x : X} {xs} (h : x ∈ xs) : w x ≤ total w xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · exact add_left (ih hx)

theorem total_bound (w : X → Nat) {xs : List X} {c : Nat}
    (h : ∀ x ∈ xs, w x ≤ c) : total w xs ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem total_dom (w f : X → Nat) {xs : List X} {k : Nat}
    (h : ∀ x ∈ xs, w x ≤ k * f x) : total w xs ≤ k * total f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,total_cons,Nat.mul_add]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem total_length (w : X → Nat) {xs : List X} (h : ∀ x, 0 < w x) :
    xs.length ≤ total w xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    rw [List.length_cons,total_cons]; omega

def Term.units : Term s A M → Nat
  | .top | .label _ | .nom _ | .self _ => 2
  | .atom i => 2 + i.log2
  | .neg c | .modal _ c => 1 + c.units
  | .conj a b => 1 + a.units + b.units
  | .ex _ c => 2 + c.units
  | .ge k _ c => 3 + k.log2 + c.units
  | .data t => 4 + t.range.log2 + t.k.log2

theorem Term.positive (c : Term s A M) : 0 < c.units := by
  cases c <;> simp only [Term.units] <;> omega

def RoleLaw.units : RoleLaw s → Nat
  | .incl w _ => 2 + w.length
  | .apart _ _ => 3

def DataLaw.units : DataLaw s → Nat
  | .range _ i => 3 + i.log2
  | _ => 3

def Key.width {C} (k : Key s C) := 1 + k.obj.length + k.dat.length

def Sig.size (s : Sig) := 1 + s.names + s.aux + s.roles + s.props

def Task.structureSize {C} (t : Task s C) :=
  s.size + total RoleLaw.units t.roles + total DataLaw.units t.datas + total Key.width t.keys

def Task.size (t : Task s (Term s A M)) := t.structureSize + total Term.units t.roots

def Flat.size (t : Flat s m) :=
  t.task.size + total (fun i => (t.body i).units) (List.finRange m)

theorem Task.root_bound (t : Task s (Term s A M)) (c) (h : c ∈ t.roots) :
    c.units ≤ t.size := add_left (total_member Term.units h)

theorem Task.sig_bound (t : Task s (Term s A M)) : s.size ≤ t.size := by
  unfold Task.size Task.structureSize; omega

theorem Flat.sig_bound (t : Flat s m) : s.size ≤ t.size :=
  Nat.le_add_right_of_le t.task.sig_bound

theorem Flat.body_bound (t : Flat s m) (i) : (t.body i).units ≤ t.size :=
  add_left (total_member (fun i => (t.body i).units) (fin_mem i))

theorem Flat.slot_bound (t : Flat s m) : m ≤ t.size := by
  have h := total_length (fun i => (t.body i).units) (xs := List.finRange m)
    (fun i => (t.body i).positive)
  rw [List.length_finRange] at h
  exact add_left h

theorem bodies_length (c : Expr s) : (bodies c).length ≤ c.units := by
  induction c <;> simp only [bodies,List.length_append,List.length_cons,List.length_nil,Term.units] <;> omega

theorem bodies_subterm (c : Expr s) {a} (h : a ∈ bodies c) : a.units ≤ c.units := by
  induction c with
  | neg c ih | ex _ c ih | ge _ _ c ih =>
    have := ih h; simp only [Term.units]; omega
  | conj a b ih jh =>
    rw [Term.units]
    rcases List.mem_append.mp h with h|h
    · have := ih h; omega
    · have := jh h; omega
  | modal k c ih =>
    rcases List.mem_cons.mp h with rfl|h
    · cases k <;> simp [polar,Term.units]
    · have := ih h; rw [Term.units]; omega
  | label i => exact nomatch i
  | _ => contradiction

theorem table_length (t : Input s) : (table t).length ≤ t.size := by
  apply Nat.le_trans (distinct_length _)
  apply add_left
  rw [List.length_flatMap]
  change total (fun a => (bodies a).length) t.roots ≤ _
  simpa using total_dom _ Term.units (xs := t.roots) (k := 1)
    (fun c _ => show (bodies c).length ≤ 1 * c.units by simpa using bodies_length c)

theorem entry_bound (t : Input s) (i : Fin (table t).length) :
    ((table t).get i).units ≤ t.size := by
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp ((mem_distinct ..).mp ((table t).get_mem i))
  exact Nat.le_trans (bodies_subterm c h) (t.root_bound c hc)

theorem index_bound (tab : List (Expr s)) (c) : (index tab c).units ≤ 3 := by
  unfold index
  split <;> simp [Term.units,Term.bot]

theorem flat_bound (tab : List (Expr s)) (c : Expr s) : (flat tab c).units ≤ 2 * c.units := by
  induction c with
  | modal k c =>
    have := c.positive
    have := index_bound tab c
    have := index_bound tab c.neg
    cases k <;> simp only [flat,Term.units] <;> omega
  | label i => exact nomatch i
  | _ => simp only [flat,Term.units] <;> omega

theorem Task.map_roots (t : Task s X) (f : X → Y) :
    (t.map f).roots = t.roots.map f := by
  simp [Task.roots,Task.map,Key.map,List.map_map,Function.comp_def]

theorem Task.map_structure (t : Task s X) (f : X → Y) :
    (t.map f).structureSize = t.structureSize := by
  simp only [Task.structureSize,Task.map,total_map]
  rfl

theorem task_bound (t : Input s) : (compile t).task.size ≤ 2 * t.size := by
  unfold compile Task.size
  dsimp only
  rw [Task.map_structure,Task.map_roots,total_map]
  refine Nat.le_trans (Nat.add_le_add_left (total_dom _ Term.units (xs:=t.roots) (k:=2)
    (fun c _ => flat_bound (table t) c)) _) ?_
  omega

theorem compile_bound (t : Input s) :
    (compile t).size ≤ 2*t.size + t.size * (2*t.size) := by
  refine Nat.add_le_add (task_bound t) ?_
  refine Nat.le_trans (total_bound _ (c := 2*t.size) ?_) ?_
  · intro i _
    exact Nat.le_trans (flat_bound (table t) ((table t).get i)) (Nat.mul_le_mul_left _ (entry_bound _ i))
  · rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ (table_length _)

end ModalDL.DL
