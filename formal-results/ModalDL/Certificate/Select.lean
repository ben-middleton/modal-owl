import ModalDL.Certificate.Checks

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance Classical
noncomputable section
variable {s : Sig} {m : Nat} {A B : Type} {d : DataMap}

theorem sample_all {p : A → Prop} {k} (h : ¬Count k p) (x) (e : p x) :
    x ∈ sample k p := by
  rw [Graph.sample,dif_neg h]
  exact contained (fun z => h (z k)) x e

theorem gather_size (f : A → B → Prop) (a : A → Nat) (l) :
    (l.flatMap (fun x => sample (a x) (f x))).length ≤ total a l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,total_cons]
    exact Nat.add_le_add (sample_size ..) ih

theorem counts {xs : List A} (d : xs.Nodup) (p : A → Prop) (k) :
    Count k (fun x => x ∈ xs ∧ p x) ↔ k ≤ takeCount xs p :=
  available (in_part d p) _

theorem image_count {f : A → B} {p : A → Prop} {q : B → Prop} (xs : List A)
    (e : ∀ x ∈ xs, p x ↔ q (f x)) :
    takeCount (xs.map f) q=takeCount xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have z := e x (List.mem_cons_self ..)
    have t := ih (fun a k => e a (List.mem_cons_of_mem _ k))
    by_cases a : p x
    · simpa [takeCount,Balance.choose,a,z.mp a] using t
    · simpa [takeCount,Balance.choose,a,mt z.mpr a] using t

variable (l : Model s m d) (t : Theory s m)

def qualifies (x : l.Obj) : C s m → l.Obj → Prop
  | .some r c | .ge _ r c => fun y => l.rel r x y ∧ l.atC c y
  | .only r c => fun y => l.rel r x y ∧ ¬l.atC c y
  | _ => fun _ => False

def candidates (x : l.Obj) :=
  (terms t).flatMap fun c => sample (bill c) (qualifies l x c)

def picked (x : l.Obj) := Balance.choose (· ≠ x) (distinct (candidates l t x))

theorem picked_iff (x y) : y ∈ picked l t x ↔ y ∈ candidates l t x ∧ y≠x := by
  simp [picked]

theorem distinct_picked (x) : (picked l t x).Nodup := nodup_filter _ (nodup _)

theorem picked_length (x) : (picked l t x).length ≤ degree t :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (distinct_length _)
    (add_left (gather_size (qualifies l x) bill (terms t))))

theorem visits (x) : (x::picked l t x).Nodup := by
  rw [List.nodup_cons,picked_iff]
  exact ⟨fun p => p.2 rfl,distinct_picked ..⟩

variable {l t} {x y : l.Obj} {c : C s m}

theorem keeps (h : c ∈ terms t) (e : y ∈ sample (bill c) (qualifies l x c)) :
    y ∈ x::picked l t x := by
  by_cases a : y=x
  · exact List.mem_cons.mpr (.inl a)
  · exact List.mem_cons_of_mem _ ((picked_iff ..).mpr ⟨List.mem_flatMap.mpr ⟨_,h,e⟩,a⟩)

theorem picked_count (h : c ∈ terms t) (x : l.Obj) :
    Count (bill c) (qualifies l x c) ↔
      bill c ≤ takeCount (x::picked l t x) (qualifies l x c) := by
  rw [← counts (visits ..)]
  exact ⟨fun e => count_mono (fun _ k => ⟨keeps h k.1,k.2⟩)
    (sample_enough (Nat.le_refl _) e),count_mono (fun _ => And.right)⟩

theorem full (h : c ∈ terms t) (e : x≠y) (g : qualifies l x c y)
    (k : y ∉ picked l t x) : Count (bill c) (qualifies l x c) := by
  apply byContradiction
  intro p
  exact (List.mem_cons.mp (keeps h (sample_all p _ g))).elim (Ne.symm e) k

end
end ModalDL.Certificate
