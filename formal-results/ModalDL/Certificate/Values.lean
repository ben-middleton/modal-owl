import ModalDL.Certificate.Capacity

namespace ModalDL.Certificate.Values
open DL Roles Target Time Balance
variable {s : Sig} {m : Nat} {d : DataMap}
noncomputable section

abbrev Col := D × D
def ranges (t : Theory s m) :=
  (t.flatMap fun a => match a with | .drange _ i => [i] | _ => []) ++
  ((terms t).flatMap fun a => match a with | .data _ _ i => [i] | _ => [])
def fields (t : Theory s m) :=
  (t.flatMap fun a => match a with
    | .drange p _ => [p] | .dsub p q | .dapart p q => [p,q] | _ => []) ++
  ((terms t).flatMap fun a => match a with | .data _ p _ => [p] | _ => [])

def uses (p : Data s) (a : Col) := p≠none ∧ Enc.field p ∈ a.2.list
def qualifies (p : Data s) (i : Nat) (a : Col) := uses p a ∧ bit a.1 i

def law (a : Col) : Ax s m → Prop
  | .dsub p q => uses p a → uses q a
  | .dapart p q => uses p a → uses q a → False
  | .drange p i => uses p a → bit a.1 i
  | _ => True

def check (u : D) (xs : List Col) : C s m → Prop
  | c@(.data k p i) => holds u c ↔ k ≤ takeCount xs (qualifies p i)
  | _ => True

variable (t : Theory s m)
def pattern (a : Col) := vector (ranges t) a.1
def amount (xs : List Col) (a : Col) := takeCount xs (fun b => pattern t b=pattern t a)

structure Row (u : D) (xs : List Col) : Prop where
  laws : ∀ a ∈ xs, ∀ i ∈ t, law a i
  tests : ∀ c ∈ terms t, check u xs c

def Possible (d : DataMap) (xs : List Col) := ∀ a ∈ xs, Count (amount t xs a) (matchesAll d (pattern t a))

variable {t} {xs : List Col} {u : D}

theorem ax_range {p i} (h : Ax.drange p i ∈ t) : i ∈ ranges t :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,h,List.mem_singleton_self _⟩)
theorem test_range {p i k} (h : C.data k p i ∈ terms t) : i ∈ ranges t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,List.mem_singleton_self _⟩)

def restore (xs : List Col) (g : Fin xs.length → d.Val) (p : Field s) (v : d.Val) :=
  ∃ i, g i=v ∧ uses (some p) (xs.get i)

variable {g : Fin xs.length → d.Val}

theorem restored (g : Fin xs.length → d.Val) (p : Data s) (v) :
    dat (d:=d) (restore (d:=d) xs g) p v ↔ ∃ i, g i=v ∧ uses p (xs.get i) := by
  cases p with
  | some p => rfl
  | none => simp [dat,uses]

theorem valid_law (h : Row t u xs) (f : ∀ i, matchesAll d (pattern t (xs.get i)) (g i))
    (inj : ∀ i j, g i=g j → i=j) (a) (e : a ∈ t) :
    dataAx (d:=d) (restore (d:=d) xs g) a := by
  cases a <;> try exact trivial
  · rename_i p q
    rintro v k
    obtain ⟨i,rfl,z⟩ := (restored (d:=d) ..).mp k
    exact (restored (d:=d) ..).mpr ⟨i,rfl,h.laws _ (xs.get_mem i) _ e z⟩
  · intro v k j
    obtain ⟨i,rfl,z⟩ := (restored (d:=d) ..).mp k
    obtain ⟨r,w,y⟩ := (restored (d:=d) ..).mp j
    cases inj r i w
    exact h.laws _ (xs.get_mem i) _ e z y
  · intro v k
    obtain ⟨i,rfl,z⟩ := (restored (d:=d) ..).mp k
    exact (spec.mp (f i) _ (ax_range e)).mpr (h.laws _ (xs.get_mem i) _ e z)

theorem valid_test (h : Row t u xs) (f : ∀ i, matchesAll d (pattern t (xs.get i)) (g i))
    (inj : ∀ i j, g i=g j → i=j) (c) (e : c ∈ terms t) :
    dataTest (d:=d) u (restore (d:=d) xs g) c := by
  cases c <;> try exact trivial
  rename_i k p i
  have z := h.tests _ e
  rw [check,← index_count] at z
  apply z.trans
  apply count_transport k g inj
  · intro j
    rw [qualifies,restored (d:=d),spec.mp (f j) _ (test_range e)]
    exact and_congr ⟨fun w => ⟨j,rfl,w⟩,fun ⟨l,h,u⟩ => inj l j h ▸ u⟩ Iff.rfl
  · intro v w
    obtain ⟨j,k,_⟩ := (restored (d:=d) ..).mp w.1
    exact ⟨j,k⟩

theorem realize (h : Row t u xs) (e : Possible t d xs) : ∃ f, DataOK t d u f := by
  obtain ⟨g,f,inj⟩ := allocate xs (pattern t) (matchesAll d)
    (fun _ _ _ _ _ => separate) e
  exact ⟨_,valid_law h f inj,valid_test h f inj⟩

end
end ModalDL.Certificate.Values
