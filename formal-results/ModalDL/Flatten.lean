import ModalDL.Language

/-! Structural translation. A box takes the negative of the slot for
the negated operand. No equivalence between labels and their operands is
assumed inside an ordinary model. -/

namespace ModalDL.DL
variable {s : Sig} {d : DataMap} {m : Nat}

def distinct {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct {X : Type} [DecidableEq X] (x : X) (xs : List X) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,by rintro (rfl|hx) <;> assumption⟩
    · simp only [List.mem_cons,ih]

theorem distinct_length {X : Type} [DecidableEq X] (xs : List X) :
    (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split <;> simp <;> omega

def polar : Modality → Expr s → Expr s
  | .dia, c => c
  | .box, c => .neg c

def bodies : Expr s → List (Expr s)
  | .conj a b => bodies a ++ bodies b
  | .neg c | .ex _ c | .ge _ _ c => bodies c
  | .modal k a => polar k a :: bodies a
  | _ => []

theorem nested (c : Expr s) {a b} (ha : a ∈ bodies c) (hb : b ∈ bodies a) :
    b ∈ bodies c := by
  induction c with
  | conj a b l r =>
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ (l h)
    · exact List.mem_append_right _ (r h)
  | neg _ ih | ex _ _ ih | ge _ _ _ ih => exact ih ha
  | modal k a ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · cases k <;> exact List.mem_cons_of_mem _ hb
    · exact List.mem_cons_of_mem _ (ih h)
  | label i => exact nomatch i
  | _ => contradiction

def table (t : Input s) := distinct (t.roots.flatMap bodies)

def Occurs (tab : List (Expr s)) (c : Expr s) := ∀ a ∈ bodies c, a ∈ tab

theorem root_occurs (t : Input s) (c) (h : c ∈ t.roots) : Occurs (table t) c :=
  fun _ ha => (mem_distinct ..).mpr (List.mem_flatMap.mpr ⟨_,h,ha⟩)

theorem entry_occurs (t : Input s) (i : Fin (table t).length) : Occurs (table t) ((table t).get i) := by
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp ((mem_distinct ..).mp ((table t).get_mem i))
  exact fun a ha => root_occurs t c hc a (nested c he ha)

def index (tab : List (Expr s)) (c : Expr s) : Plain s tab.length :=
  if h : c ∈ tab then .label ⟨tab.idxOf c,List.idxOf_lt_length h⟩ else .bot

theorem at_idx {X : Type} [DecidableEq X] {x : X} {xs : List X} (h : x ∈ xs) :
    xs.get ⟨xs.idxOf x,List.idxOf_lt_length h⟩ = x := by
  rw [List.get_eq_getElem]
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp
    · have hx := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,e] using ih hx

theorem index_spec {tab : List (Expr s)} {c} (h : c ∈ tab) :
    ∃ i, index tab c = .label i ∧ tab.get i = c :=
  ⟨_,dif_pos h,at_idx h⟩

def flat (tab : List (Expr s)) : Expr s → Plain s tab.length
  | .top => .top
  | .atom i => .atom i
  | .label i => nomatch i
  | .nom a => .nom a
  | .neg c => .neg (flat tab c)
  | .conj a b => .conj (flat tab a) (flat tab b)
  | .ex r c => .ex r (flat tab c)
  | .ge k r c => .ge k r (flat tab c)
  | .self r => .self r
  | .data t => .data t
  | .modal .dia c => index tab c
  | .modal .box c => .neg (index tab (.neg c))

/-- This induction works in both directions. In an expansion of an existing
model the right side determines the bit. When reconstructing the frame,
the induction hypothesis on the immediate operand can be used to read
the bit from the cluster law. -/
theorem flat_spec (tab : List (Expr s)) (f : Frame s d)
    (b : ∀ w, (f.loc w).Obj → Bits tab.length)
    (bits : ∀ i w x,
      (∀ v y, plain ⟨f.loc v,b v⟩ (flat tab (tab.get i)) y ↔ eval f (tab.get i) v y) →
      (b w x i = true ↔ ∃ v y, f.id w x = f.id v y ∧ eval f (tab.get i) v y))
    (c : Expr s) (ok : Occurs tab c) (w x) :
    plain ⟨f.loc w,b w⟩ (flat tab c) x ↔ eval f c w x := by
  induction c generalizing w x with
  | label i => exact nomatch i
  | neg c ih => exact not_congr (ih ok _ _)
  | conj a c ih jh =>
    exact and_congr (ih (fun _ h => ok _ (List.mem_append_left _ h)) _ _)
      (jh (fun _ h => ok _ (List.mem_append_right _ h)) _ _)
  | ex r c ih =>
    exact exists_congr fun y => and_congr Iff.rfl (ih ok w y)
  | ge k r c ih =>
    exact count_congr k fun y => and_congr Iff.rfl (ih ok w y)
  | modal k c ih =>
    obtain ⟨i,hi,hget⟩ := index_spec (ok _ (List.mem_cons_self ..))
    have step := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    have law := bits i w x
    rw [hget] at law
    cases k with
    | dia =>
      simp only [polar] at hi
      simp only [flat,hi]
      exact law step
    | box =>
      simp only [polar] at hi
      simp only [flat,hi]
      have g := law (fun v y => not_congr (step v y))
      simp only [polar,eval] at g
      simp only [plain,eval,g,not_exists,not_and,Classical.not_not]
  | _ => exact Iff.rfl

section Transport
variable {C D : Type}

theorem map_laws (t : Task s C) (l : Local s d) (v : C → l.Obj → Prop)
    (f : C → D) (z : D → l.Obj → Prop)
    (h : ∀ c ∈ t.roots, ∀ x, z (f c) x ↔ v c x) :
    Laws (t.map f) l z ↔ Laws t l v := by
  have left (p) (hp : p ∈ t.sub) := h p.1 (by
    simp only [Task.roots,List.mem_append]
    exact Or.inl (Or.inr (Or.inl (List.mem_map_of_mem hp))))
  have right (p) (hp : p ∈ t.sub) := h p.2 (by
    simp only [Task.roots,List.mem_append]
    exact Or.inl (Or.inr (Or.inr (List.mem_map_of_mem hp))))
  have key (k) (hk : k ∈ t.keys) : (k.map f).holds l z ↔ k.holds l v := by
    have e := h k.cls (List.mem_append_right _ (List.mem_map_of_mem hk))
    simp only [Key.holds,Key.map,e]
  constructor
  · intro a
    refine ⟨a.roles,a.datas,?_,fun k hk => (key k hk).mp (a.keys _ (List.mem_map_of_mem hk))⟩
    intro p hp x hx
    exact (right p hp x).mp (a.sub _ (List.mem_map_of_mem hp) x ((left p hp x).mpr hx))
  · intro a
    refine ⟨a.roles,a.datas,?_,?_⟩
    · intro q hq x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact (right p hp x).mpr (a.sub _ hp x ((left p hp x).mp hx))
    · intro q hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact (key k hk).mpr (a.keys k hk)

theorem map_req {X : Type} (cs : List C) (v : C → X → Prop)
    (f : C → D) (z : D → X → Prop)
    (h : ∀ c ∈ cs, ∀ x, z (f c) x ↔ v c x) :
    Required z (cs.map f) ↔ Required v cs := by
  constructor
  · intro a c hc
    exact (exists_congr (h c hc)).mp (a _ (List.mem_map_of_mem hc))
  · intro a e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    exact (exists_congr (h c hc)).mpr (a _ hc)

theorem Task.here_mem (t : Task s C) {c} (h : c ∈ t.here) : c ∈ t.roots :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem Task.there_mem (t : Task s C) {c} (h : c ∈ t.there) : c ∈ t.roots :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
end Transport

end ModalDL.DL
