import ModalDL.Certificate.Keys

/-! A mask records a subset of a directory. All operations on
untrusted masks are just finite membership tests. -/
namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance
variable {s : Sig} {m : Nat} {A : Type}

noncomputable section
def record (f : A → D) (xs : List A) (p : A → Prop) := D.seq f (Balance.choose p xs)

theorem read_record {f : A → D} (e : ∀ a b, f a=f b ↔ a=b) {xs : List A} {a}
    (h : a ∈ xs) (p : A → Prop) : f a ∈ (record f xs p).list ↔ p a := by
  simp only [record,D.list_seq,List.mem_map,mem_choose,e,exists_eq_right,h,true_and]

theorem record_mass (f : A → D) (xs : List A) (p : A → Prop) :
    (record f xs p).mass ≤ (D.seq f xs).mass := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    open Classical in
    simp only [record,Balance.choose,List.filter_cons,decide_eq_true_eq,D.seq,D.mass] at *
    split
    · rw [D.seq,D.mass]; omega
    · omega

def masks (f : A → D) : List A → List D
  | [] => [.num 0]
  | x::xs => masks f xs ++ (masks f xs).map (D.pair (f x))

theorem record_mem (f : A → D) (xs : List A) (p : A → Prop) :
    record f xs p ∈ masks f xs := by
  induction xs with
  | nil => exact List.mem_singleton_self _
  | cons a xs ih =>
    open Classical in
    simp only [record,Balance.choose,List.filter_cons,decide_eq_true_eq,masks,List.mem_append] at *
    split
    · exact .inr (List.mem_map_of_mem ih)
    · exact .inl ih

theorem masks_size (f : A → D) (xs : List A) : (masks f xs).length=2^xs.length := by
  induction xs <;> simp [masks, *,Nat.pow_succ,Nat.mul_two]

def holds (u : D) (c : C s m) := key (.term c) ∈ u.list
def tracks (u : D) (a : Node s m) (c : C s m) (v : Bool) (q : D) :=
  key (.watch a c v q) ∈ u.list

abbrev Edge := D × D
abbrev Local := Star D Edge

def revEdge : Reverse Edge := ⟨Prod.swap,fun _ => rfl⟩
def has (l : Edge) (a : Node s m) := key (.self a) ∈ l.1.list
def loopAt (u : D) : Edge := (u,u)
def marked (l : Edge) := revEdge.inv l

def signs (s : Sig) (m : Nat) := (alphabet s m).map Bit.self
def known (s : Sig) (m : Nat) := masks key (signs s m)
def pairs (s : Sig) (m : Nat) :=
  (known s m).flatMap fun a => (known s m).map (Prod.mk a)

theorem pairs_size (s m) :
    (pairs s m).length ≤ 2^(alphabet s m).length * 2^(alphabet s m).length := by
  have k : (known s m).length = 2^(alphabet s m).length := by
    rw [known,masks_size,signs,List.length_map]
  conv => rhs; rw [← k]
  exact flat_le _ _ _ (fun _ => by simp)

variable {d : DataMap} (l : Model s m d)

def shade (x y : l.Obj) := record key (signs s m) (fun z => ∃ a, z=.self a ∧ rel l a x y)
def label (x y : l.Obj) : Edge := (shade l x y,shade l y x)

theorem label_mem (x y) : label l x y ∈ pairs s m :=
  List.mem_flatMap.mpr ⟨_,record_mem ..,List.mem_map_of_mem (record_mem ..)⟩

theorem label_iff (x y) (a : Node s m) : has (label l x y) a ↔ rel l a x y := by
  have k : Bit.self a ∈ signs s m := List.mem_map_of_mem (mem_alphabet a)
  simp [has,label,shade,read_record key_inj k]

variable (t : Theory s m) (b : Bank (Node s m))

/-- Truth of the obligation after reaching state q. -/
def continuation (x : l.Obj) (a : Node s m) (c : C s m) (v : Bool) (q : (b.machine a).Q) :=
  ∀ w, (b.machine a).Run q w → ∀ y, walk (rel l) w x y → (l.atC c y ↔ v=true)

def information (x : l.Obj) : Bit s m → Prop
  | .term c => l.atC c x
  | .self a => rel l a x x
  | .watch a c v i => ∃ q, b.name a q=i ∧ continuation l b x a c v q

def paint (x : l.Obj) := record key (keys t b) (information l b x)

variable {t} {c : C s m}

theorem paint_iff (x) (h : c ∈ terms t) :
    holds (paint l t b x) c ↔ l.atC c x :=
  read_record key_inj (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem h))) _

theorem loop_iff (t : Theory s m) (x) (a : Node s m) :
    has (loopAt (paint l t b x)) a ↔ rel l a x x :=
  read_record key_inj (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (mem_alphabet a)))) _

theorem tracks_iff (x) {a : Node s m} {q : (b.machine a).Q} (v)
    (i : c ∈ terms t) (j : b.name a q ∈ stateNames b a) :
    tracks (paint l t b x) a c v (b.name a q) ↔ continuation l b x a c v q := by
  rw [tracks,paint,read_record key_inj (includes_key i j v),information]
  exact ⟨fun ⟨r,e,k⟩ => b.inj a _ _ e ▸ k,fun k => ⟨_,rfl,k⟩⟩

end
end ModalDL.Certificate
