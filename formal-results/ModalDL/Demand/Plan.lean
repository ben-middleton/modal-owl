import ModalDL.Demand.Solve

/-! A rigid assignment takes one bit per named label and one per
unordered pair of different names. Only the prefix is imposed in a
partial test, though every fixed positive bit still requires a witness. -/
namespace ModalDL.Demand
open DL
variable {n m : Nat} {p : Problem n m}

abbrev Row := Nat → Bool

def namedBits (n m : Nat) :=
  (List.finRange n).flatMap (fun a => (List.finRange m).map (Prod.mk a))

def slots (n m : Nat) :=
  (namedBits n m).map (fun z => Choice.label z.1 z.2) ++
    (List.finRange n).flatMap (fun a =>
      ((List.finRange n).filter (fun b => decide (b.val < a.val))).map (Choice.same a))

def pos (c : Choice n m) := (slots n m).idxOf c
def width (n m : Nat) := (slots n m).length

theorem listed (a : Fin n) (i : Fin m) : (a,i) ∈ namedBits n m := by
  simp [namedBits]

@[simp] theorem label_mem (a : Fin n) (i : Fin m) : .label a i ∈ slots n m := by
  exact List.mem_append_left _ (List.mem_map_of_mem (listed a i))

@[simp] theorem same_mem (a b : Fin n) :
    Choice.same a b ∈ slots n m ↔ b.val<a.val := by
  simp [slots]

theorem position {c : Choice n m} (h : c ∈ slots n m) : pos c < width n m :=
  List.idxOf_lt_length h

def plan (n m : Nat) (y : Row) (k : Nat) : Plan n m where
  pin := true
  facts := ((slots n m).filter (fun c => decide (pos c < k))).map (fun c => (c,y (pos c)))
  witnesses := (namedBits n m).filter (fun z => y (pos (.label z.1 z.2)))

theorem root_pos (y : Row) (k) (a : Fin n) (i : Fin m) :
    .named a i ∈ roots (plan n m y k) ↔ y (pos (.label a i))=true := by
  rw [named_mem]
  simp [plan,listed]

theorem fact_iff {y k} {s : p.State} :
    base p (plan n m y k) s ↔
    (∀ c ∈ slots n m, pos c < k → (observed p s c ↔ y (pos c)=true)) ∧
    (∀ x i, p.body s x i → p.bits s x i=true) := by
  simp only [base,plan,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]

abbrev whole (n m : Nat) (y : Row) := plan n m y (width n m)

theorem plan_free (n m : Nat) (y k) (p : Problem n m) (s) (x) :
    free p (plan n m y k) s x ↔ Unnamed p s x := by simp [free,plan]

theorem goal_eq (y : Row) (k) (s : p.State) (q) :
    target p (plan n m y k) s q ↔ q.holds p s := by
  cases q <;> simp [target,Need.holds,plan_free]

def sameBit (m : Nat) (y : Row) (a b : Fin n) :=
  if a.val = b.val then true else
    if b.val < a.val then y (pos (m:=m) (.same a b)) else y (pos (m:=m) (.same b a))

noncomputable def table (n m : Nat) (y : Row) (X : Family m) : Diagram n m := by
  classical
  exact ⟨sameBit m y,fun a i => y (pos (.label a i)),fun t => decide (X t)⟩

theorem admit_world {s : p.State} {y X} (g : base p (whole n m y) s)
    (c : ∀ x, free p (whole n m y) s x → X (p.bits s x)) :
    Admits p (table n m y X) s := by
  obtain ⟨f,r⟩ := fact_iff.mp g
  refine ⟨?_,?_,r,?_⟩
  · intro a b
    simp only [table,sameBit]
    split
    · rename_i e
      rw [Fin.ext e]; simp
    · split
      · rename_i e
        have t := (same_mem (m:=m) a b).mpr e
        exact f _ t (position t)
      · have t := (same_mem (m:=m) b a).mpr (by omega)
        rw [eq_comm (a:=p.name s a)]
        exact f _ t (position t)
  · intro a
    funext i
    exact Bool.eq_iff_iff.mpr (f _ (label_mem a i) (position (label_mem a i)))
  · intro x hx
    simpa [table] using c x ((plan_free ..).mpr hx)

theorem to_supported {y X} (h : Solution p (whole n m y) X) :
    Supported p (table n m y X) := by
  have lift (q) (t : valid p (whole n m y) X q) :
      ∃ s, Admits p (table n m y X) s ∧ q.holds p s := by
    obtain ⟨s,b,g,c⟩ := t
    exact ⟨s,admit_world b c,(goal_eq ..).mp g⟩
  intro q a
  apply lift
  cases q with
  | point => exact h.1 _ (point_mem _)
  | goal => exact h.1 _ (goal_mem _)
  | named i j => exact h.1 _ ((root_pos ..).mpr a)
  | other t i =>
    simp only [Need.active,table,Bool.and_eq_true,decide_eq_true_eq] at a
    exact h.2 _ a.1 _ a.2

def value (g : Diagram n m) : Choice n m → Bool
  | .label a i => g.fixed a i
  | .same a b => g.same a b

def row (g : Diagram n m) (i : Nat) : Bool :=
  ((slots n m)[i]?.map (value g)).getD false

theorem at_slot (g : Diagram n m) {c} (h : c ∈ slots n m) :
    row g (pos c) = value g c := by
  rw [row,pos,List.getElem?_eq_getElem (List.idxOf_lt_length h)]
  exact congrArg (value g) (at_idx h)

theorem of_supported {g : Diagram n m} (h : Supported p g) :
    Solution p (whole n m (row g)) (fun t => g.allowed t=true) := by
  have lift (q) (a : q.active g=true) :
      valid p (whole n m (row g)) (fun t => g.allowed t=true) q := by
    obtain ⟨s,k,w⟩ := h q a
    refine ⟨s,fact_iff.mpr ⟨?_,k.refl⟩,(goal_eq ..).mpr w,fun x hx => k.cover x
      ((plan_free ..).mp hx)⟩
    intro c hc _
    rw [at_slot g hc]
    cases c with
    | label a i => simp [observed,k.stable,value]
    | same a b => exact k.eq a b
  constructor
  · intro q r
    apply lift
    cases q with
    | point | goal => rfl
    | named a i =>
      have e := (root_pos ..).mp r
      rw [at_slot g (label_mem ..)] at e
      exact e
    | other t i => exact (other_mem _ _ _ r).elim
  · exact fun t ht i hi => lift _ (Bool.and_eq_true_iff.mpr ⟨ht,hi⟩)

theorem whole_correct :
    (∃ y X, Solution p (whole n m y) X) ↔ Nonempty (Cluster p) := by
  rw [cluster_iff]
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,to_supported h⟩,fun ⟨g,h⟩ => ⟨row g,_,of_supported h⟩⟩

end ModalDL.Demand
