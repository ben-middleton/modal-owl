import ModalDL.Balance.Sheet

/-! Split the problem on finite and infinite rows. Retain all
distinguished objects once. Further objects are drawn outside that
reserve. For every infinite side pick a representative avoiding all
finite sides, to be repeated countably often. -/
namespace ModalDL.Balance
open DL Classical
noncomputable section

variable {A : Type} (base : List A) (tests : List (A → Prop))

def listing (p : A → Prop) : List A :=
  if h : ∃ l, Lists l p then h.choose else []

theorem contained {p : A → Prop} (h : ¬ Wide p) (x) (k : p x) : x ∈ listing p := by
  have e := (listed_or_wide _).resolve_right h
  rw [listing,dif_pos e]
  exact (e.choose_spec.exact _).mpr k

def stock := distinct (choose (fun x => x ∉ base) (tests.flatMap listing))

theorem clean (x) (h : x ∈ stock base tests) : x ∉ base :=
  ((mem_choose _).mp ((mem_distinct ..).mp h)).2

theorem stock_full (p : A → Prop) (hp : p ∈ tests) (k : ¬Wide p) {x} (u : x ∉ base)
    (e : p x) : x ∈ stock base tests :=
  (mem_distinct ..).mpr ((mem_choose _).mpr
    ⟨List.mem_flatMap.mpr ⟨p,hp,contained k x e⟩,u⟩)

theorem count_stock (d : base.Nodup) (p : A → Prop) (hp : p ∈ tests) (k : ¬Wide p) :
    size p=.few (takeCount (stock base tests) p + takeCount base p) := by
  have rest : size (fun x => x ∉ base ∧ p x)=.few (takeCount (stock base tests) p) := by
    rw [← in_part (show (stock base tests).Nodup from nodup _)]
    exact size_congr fun x =>
      ⟨fun h => ⟨stock_full base tests p hp k h.1 h.2,h.2⟩,fun h => ⟨clean base tests _ h.1,h.2⟩⟩
  rw [outside d p,rest,Nat.add_comm]; rfl

def spare (p : A → Prop) : List A :=
  if h : Wide p then [(wide_avoid h (base ++ stock base tests)).choose] else []

def rest := tests.flatMap (spare base tests)

theorem rest_clean {x} (h : x ∈ rest base tests) : x ∉ base ∧ x ∉ stock base tests := by
  obtain ⟨p,_,e⟩ := List.mem_flatMap.mp h
  unfold spare at e
  split at e
  · rename_i k
    obtain rfl := List.mem_singleton.mp e
    simpa only [List.mem_append,not_or] using
      (wide_avoid k (base ++ stock base tests)).choose_spec.1
  contradiction

theorem rest_len : (rest base tests).length ≤ tests.length := by
  have h (l : List (A → Prop)) : (l.flatMap (spare base tests)).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have k : (spare base tests p).length ≤ 1 := by unfold spare; split <;> simp
      omega
  exact h _

theorem rest_infinite (p : A → Prop) (hp : p ∈ tests) (h : Wide p) :
    Sheet.value p (Sheet.extra (rest base tests))=.many := by
  have k := wide_avoid h (base ++ stock base tests)
  refine Sheet.extra_full ⟨k.choose,List.mem_flatMap.mpr ⟨p,hp,?_⟩,k.choose_spec.2⟩
  simp [spare,h]

theorem rest_finite (p : A → Prop) (hp : p ∈ tests) (h : ¬Wide p) :
    Sheet.value p (Sheet.extra (rest base tests))=.few 0 :=
  Sheet.extra_empty fun _ k u => (rest_clean base tests k).2
    (stock_full base tests p hp h (rest_clean base tests k).1 u)

end
end ModalDL.Balance
