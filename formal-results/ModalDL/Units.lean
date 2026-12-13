import ModalDL.Translation
import ModalDL.Polynomial

/-! Count each indexed symbol, tag and binder in the target. The
components of a generated name are a bounded number of indices. The
unbounded input numbers, including counts embedded in field names,
are charged in binary on each occurrence. -/
namespace ModalDL.Target
open DL Address
variable {s : Sig} {m : Nat} {X : Type}

def extra (u : Test s) := u.k.log2 + u.range.log2

def dataWidth : Data s → Nat
  | some (.part _ _ t) | some (.pool _ t) => 8 + extra t
  | _ => 8

def C.units : C s m → Nat
  | .top | .bot | .anchor => 1
  | .atom (.old i) => 5 + i.log2
  | .atom _ => 5
  | .neg c => 1 + c.units
  | .both a b | .either a b => 1 + a.units + b.units
  | .some _ c | .only _ c => 4 + c.units
  | .ge k _ c => 5 + k.log2 + c.units
  | .self _ => 4
  | .data k p r => 3 + k.log2 + dataWidth p + r.log2

def Ax.units : Ax s m → Nat
  | .sub c e => 1 + c.units + e.units
  | .nonempty c => 1 + c.units
  | .incl rs _ => 4 + 3*rs.length
  | .apart _ _ => 7
  | .func _ => 4
  | .dsub p q | .dapart p q => 1 + dataWidth p + dataWidth q
  | .drange p i => 2 + dataWidth p + i.log2

abbrev cost (t : Theory s m) := total Ax.units t

@[simp] theorem main_width (p : P s) : dataWidth (main p) = 8 := by cases p <;> rfl
@[simp] theorem stored_width (a) (p : P s) : dataWidth (stored a p) = 8 := by cases p <;> rfl
@[simp] theorem shadow_width (g a) (p : P s) : dataWidth (shadow g a p) = 8 := by cases p <;> rfl

theorem translate_bound (c : Plain s m) : (translate c).units ≤ 3*c.units := by
  induction c with
  | modal a => exact nomatch a
  | _ =>
    simp only [translate,ask,flag,tag,C.units,main_width,Term.units] <;> omega

theorem every_bound {f : X → C s m} {xs : List X} {n k} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, (f x).units ≤ k) : (C.every (xs.map f)).units ≤ 1+n*(1+k) := by
  suffices (C.every (xs.map f)).units ≤ 1+xs.length*(1+k) from
    Nat.le_trans this (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)
  clear l
  induction xs with
  | nil => simp [C.every,C.units]
  | cons a xs ih =>
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,C.every,C.units,List.length_cons,Nat.succ_mul]
    omega

theorem any_bound {f : X → C s m} {xs : List X} {n k} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, (f x).units ≤ k) : (C.any (xs.map f)).units ≤ 1+n*(1+k) := by
  suffices (C.any (xs.map f)).units ≤ 1+xs.length*(1+k) from
    Nat.le_trans this (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)
  clear l
  induction xs with
  | nil => simp [C.any,C.units]
  | cons a xs ih =>
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,C.any,C.units,List.length_cons,Nat.succ_mul]
    omega

theorem test_length (c : Plain s m) : (tests c).length ≤ c.units := by
  induction c <;> simp only [tests,Term.units,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem test_extra (c : Plain s m) (u) (h : u ∈ tests c) : extra u ≤ c.units := by
  induction c with
  | neg c ih | ex _ c ih | ge _ _ c ih =>
    have := ih h; rw [Term.units]; omega
  | conj a b ih jh =>
    rw [Term.units]
    rcases List.mem_append.mp h with h|h
    · have := ih h; omega
    · have := jh h; omega
  | data t =>
    cases List.mem_singleton.mp h
    unfold extra; rw [Term.units]; omega
  | _ => contradiction

theorem observed_length (t : Flat s m) : (observed t).length ≤ t.size := by
  let xs := t.task.roots ++ (List.finRange m).map t.body
  have l : total Term.units xs ≤ t.size := by
    unfold xs Flat.size Task.size
    rw [total_append,total_map]
    omega
  rw [observed,List.length_flatMap]
  exact Nat.le_trans (show total (fun x => (tests x).length) xs ≤ total Term.units xs by
    simpa using total_dom (fun x => (tests x).length) Term.units (xs:=xs) (k:=1)
      (fun x _ => by simpa using test_length x)) l

theorem observed_extra (t : Flat s m) (u) (h : u ∈ observed t) : extra u ≤ t.size := by
  obtain ⟨x,hx,g⟩ := List.mem_flatMap.mp h
  refine Nat.le_trans (test_extra x u g) ?_
  rcases List.mem_append.mp hx with e | e
  · exact Nat.le_add_right_of_le (t.task.root_bound x e)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact t.body_bound i

/-- One bound suffices for every individual loop. Nested loops over
triples of indices are counted separately. -/
def span (t : Flat s m) := 3+3*t.size

structure Limits (t : Flat s m) (n : Nat) : Prop where
  size : t.size ≤ n
  names : (List.finRange s.names).length ≤ n
  people : (Target.people s).length ≤ n
  slots : (List.finRange m).length ≤ n
  columns : (Address.columns s.names m).length ≤ n
  aligned : (Target.aligned s m).length ≤ n
  guards : (Target.guards s).length ≤ n*(n*n)
  roles : t.task.roles.length ≤ n
  datas : t.task.datas.length ≤ n
  keys : t.task.keys.length ≤ n
  sub : t.task.sub.length ≤ n
  here : t.task.here.length ≤ n
  there : t.task.there.length ≤ n
  tests : (observed t).length ≤ n

theorem limits (t : Flat s m) : Limits t (span t) := by
  have s' := t.sig_bound
  unfold Sig.size at s'
  have m' := t.slot_bound
  have top := size_as_sum t.task
  have sz : t.task.size ≤ t.size := Nat.le_add_right ..
  have l := total_length RoleLaw.units (xs:=t.task.roles)
    (fun r => by cases r <;> simp [RoleLaw.units] <;> omega)
  have e := total_length DataLaw.units (xs:=t.task.datas)
    (fun r => by cases r <;> simp [DataLaw.units] <;> omega)
  have k := total_length Key.width (xs:=t.task.keys) (fun _ => by unfold Key.width; omega)
  have j := total_length weight (xs:=t.task.sub)
    (fun p => by have := p.1.positive; unfold weight; omega)
  have h := total_length _ (xs:=t.task.here) Term.positive
  have g := total_length _ (xs:=t.task.there) Term.positive
  have := observed_length t
  unfold Task.structureSize at top
  unfold span
  constructor
  case guards =>
    unfold guards
    rw [List.length_flatMap]
    apply list_bound (by rw [List.length_finRange]; omega)
    intro a _
    rw [List.length_flatMap]
    apply list_bound (by rw [List.length_finRange]; omega)
    intro b _
    simp only [List.length_map,props,List.length_cons,List.length_finRange]; omega
  all_goals
    try simp only [List.length_append,List.length_cons,List.length_nil,people,aligned,
      List.length_map,List.length_finRange,width]
    omega

end ModalDL.Target
