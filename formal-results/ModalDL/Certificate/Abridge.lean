import ModalDL.Certificate.Values

namespace ModalDL.Certificate.Values
open DL Roles Target Time Balance Classical
noncomputable section
variable {s : Sig} {m : Nat} {d : DataMap}
variable (t : Theory s m) (f : Field s → d.Val → Prop)

def describe (v : d.Val) : Col :=
  (record D.num (ranges t) (fun i => d.mem i v),
    record Enc.field (fields t) (fun p => dat (d:=d) f p v))

def testOf : C s m → d.Val → Prop
  | .data _ p i => fun v => dat (d:=d) f p v ∧ d.mem i v
  | _ => fun _ => False

def selected := distinct ((terms t).flatMap fun c => Graph.sample (bill c) (testOf (d:=d) f c))
def abridge := (selected (d:=d) t f).map (describe (d:=d) t f)

theorem length : (abridge (d:=d) t f).length ≤ degree t := by
  rw [abridge,List.length_map]
  exact Nat.le_trans (distinct_length _) (add_left (gather_size (testOf (d:=d) f) _ _))

theorem masks_small (a) (h : a ∈ abridge (d:=d) t f) :
    a.1.mass ≤ (D.seq D.num (ranges t)).mass ∧ a.2.mass ≤ (D.seq Enc.field (fields t)).mass := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨record_mass ..,record_mass ..⟩

variable {t f} {u : D}

theorem describes (v) {p} (h : p ∈ fields t) :
    uses p (describe (d:=d) t f v) ↔ dat (d:=d) f p v := by
  rw [uses,describe]
  simp only [read_record field_inj h]
  cases p <;> simp [dat]

theorem bit_iff (v) {i} (h : i ∈ ranges t) :
    bit (describe (d:=d) t f v).1 i ↔ d.mem i v :=
  read_record (fun _ _ => D.num.injEq .. |>.to_iff) h _

theorem rich (t : Theory s m) (f : Field s → d.Val → Prop) : Possible t d (abridge (d:=d) t f) := by
  intro a _
  let l := selected (d:=d) t f
  let r := describe (d:=d) t f
  let p (v) := pattern t (r v)=pattern t a
  have h : amount t (abridge (d:=d) t f) a=takeCount l p :=
    image_count l (fun _ _ => Iff.rfl)
  rw [h]
  have e : Count (takeCount l p) (fun v => v ∈ l ∧ p v) :=
    (counts (nodup _) p _).mpr (Nat.le_refl _)
  apply count_mono _ e
  intro v k
  rw [← show pattern t (r v)=pattern t a from k.2]
  exact spec.mpr (fun _ h => (bit_iff (d:=d) (f:=f) _ h).symm)

theorem laws (h : DataOK t d u f) (v) (a) (e : a ∈ t) : law (describe (d:=d) t f v) a := by
  have z := h.1 _ e
  have j (p) (y : p ∈ (match a with
    | .drange p _ => [p] | .dsub p q | .dapart p q => [p,q] | _ => [])) :
      uses p (describe (d:=d) t f v) ↔ dat (d:=d) f p v :=
    describes _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,e,y⟩))
  cases a <;> try exact trivial
  · rename_i p q
    rw [law,j p (by simp),j q (by simp)]
    exact z v
  · rename_i p q
    rw [law,j p (by simp),j q (by simp)]
    exact z v
  · rename_i p i
    rw [law,j p (by simp),bit_iff _ (ax_range e)]
    exact z v

theorem tests (h : DataOK t d u f) (c) (e : c ∈ terms t) :
    check u (abridge (d:=d) t f) c := by
  cases c <;> try exact trivial
  rename_i k p i
  let q (v) := dat (d:=d) f p v ∧ d.mem i v
  have mem : p ∈ fields t := List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,e,by simp⟩)
  have j (v) : q v ↔ qualifies p i (describe (d:=d) t f v) := by
    rw [qualifies,describes _ mem,bit_iff _ (test_range e)]
  rw [check,abridge,image_count _ (fun v _ => j v),selected,← counts (nodup _)]
  refine Iff.trans (h.2 _ e) ⟨?_,count_mono (fun _ => And.right)⟩
  intro b
  have z := Graph.sample_enough (p:=q) (Nat.le_refl k) b
  exact count_mono (fun _ t => ⟨(mem_distinct ..).mpr (List.mem_flatMap.mpr ⟨_,e,t.1⟩),t.2⟩) z

theorem local_checks (h : DataOK t d u f) : Row t u (abridge (d:=d) t f) := by
  refine ⟨?_,tests h⟩
  intro a k
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
  exact laws h v

theorem correct (t : Theory s m) (d : DataMap) (u : D) :
    (∃ f, DataOK t d u f) ↔ ∃ xs, Row t u xs ∧ Possible t d xs ∧ xs.length ≤ degree t ∧
      ∀ a ∈ xs, a.1.mass ≤ (D.seq D.num (ranges t)).mass ∧
        a.2.mass ≤ (D.seq Enc.field (fields t)).mass := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,local_checks h,rich t f,length (d:=d) t f,masks_small (d:=d) t f⟩
  · exact fun ⟨_,h,e,_⟩ => realize h e

end
end ModalDL.Certificate.Values
