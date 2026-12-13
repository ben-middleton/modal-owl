import ModalDL.Direct.Component

namespace ModalDL.Direct
open DL Shortcut Component
variable {s : Sig} {d : DataMap}

namespace Join

variable (a b : Marked s d 0)
abbrev Obj := a.loc.Obj ⊕ b.loc.Obj
def edges (r : R s) : Obj a b → Obj a b → Prop
  | .inl x, .inl y => a.loc.edges r x y
  | .inr x, .inr y => b.loc.edges r x y
  | _, _ => False

def union : Marked s d 0 where
  loc := {
    Obj := Obj a b
    inhabited := ⟨.inl (Classical.choice a.loc.inhabited)⟩
    name i := .inl (a.loc.name i)
    atom i := Sum.elim (a.loc.atom i) (b.loc.atom i)
    edges := edges a b
    row := Sum.elim a.loc.row b.loc.row
    bottom := by
      rintro (x|x)
      · exact a.loc.bottom x
      · exact b.loc.bottom x
  }
  bits _ i := Fin.elim0 i

def left : Component a (union a b) true where
  put := Sum.inl
  inj _ _ := Sum.inl.inj
  named _ _ := rfl
  atom _ _ := Iff.rfl
  data _ := rfl
  edge := by intro r _ _ _; cases r <;> rfl
  closed := by
    rintro r h x (y|y) e
    · exact ⟨_,rfl⟩
    · cases r <;> first | exact False.elim e | exact (h rfl).elim

def right : Component b (union a b) false where
  put := Sum.inr
  inj _ _ := Sum.inr.inj
  named h := nomatch h
  atom _ _ := Iff.rfl
  data _ := rfl
  edge := by intro r _ _ _; cases r <;> rfl
  closed := by
    rintro r h x (y|y) e
    · cases r <;> first | exact False.elim e | exact (h rfl).elim
    · exact ⟨_,rfl⟩

theorem role (r : RoleLaw s) (h : localLaw r) (u : r.holds a.loc.rel) (v : r.holds b.loc.rel) :
    r.holds (union a b).loc.rel := by
  cases r <;> rintro (x|x) y
  all_goals first | exact (left a b).role _ h u x y | exact (right a b).role _ h v x y

theorem laws (t : Task s (Plain s 0)) (ok : ∀ r ∈ t.roles, localLaw r)
    (both : ∀ p ∈ t.sub, ∀ k, localTerm k p.1 ∧ localTerm k p.2) (no : t.keys=[])
    (u : Laws t a.loc (plain a)) (v : Laws t b.loc (plain b)) :
    Laws t (union a b).loc (plain (union a b)) := by
  refine ⟨fun r h => role a b r (ok r h) (u.roles r h) (v.roles r h),?_,?_,by simp [no]⟩
  · rintro (x|x)
    · exact u.datas x
    · exact v.datas x
  · rintro p hp (x|x) g
    · exact ((left a b).formula _ (both p hp true).2 x).mpr
        (u.sub p hp x (((left a b).formula _ (both p hp true).1 x).mp g))
    · exact ((right a b).formula _ (both p hp false).2 x).mpr
        (v.sub p hp x (((right a b).formula _ (both p hp false).1 x).mp g))

end Join

variable {t : Input s}

theorem role_local (g : Fragment t) : ∀ r ∈ (reduce t).roles, localLaw r := by
  intro r h
  rcases List.mem_append.mp h with p|p
  · simp only [equivalence,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl <;> simp [localLaw,fresh,Role.inv]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
    have e := g.roles a ha
    cases a with
    | apart a b => exact ⟨old_ne_top _ e.1,old_ne_top _ e.2⟩
    | incl w a =>
      refine ⟨old_ne_top _ e.1,?_⟩
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact old_ne_top b (e.2 b hb)

theorem separate (g : Fragment t) (d : DataMap) :
    Holds t d ↔ Ordinary (dropGoal (reduce t)) d ∧ Ordinary (dropPoint (reduce t)) d := by
  rw [direct g]
  constructor
  · rintro ⟨a,h,u,v⟩
    exact ⟨⟨a,lawGoal.mpr h,u,by simp [dropGoal,Required]⟩,
      ⟨a,lawPoint.mpr h,by simp [dropPoint,Required],v⟩⟩
  · rintro ⟨⟨a,h,u,_⟩,⟨b,p,_,v⟩⟩
    refine ⟨Join.union a b,Join.laws a b _ (role_local g) ?_ rfl (lawGoal.mp h) (lawPoint.mp p),
      (Join.left a b).requirements _ ?_ u,(Join.right a b).requirements _ ?_ v⟩
    · intro x hx k
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨translated _ false (g.laws _ hy).1 (by simp),translated _ false (g.laws _ hy).2 (by simp)⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact translated _ true (g.here _ hy) id
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact translated _ false (g.there _ hy) id

/-- After the consistency check only the translated laws and goal
are needed. The rigid ties may all be checked on the actual side. -/
theorem classify (g : Fragment t) (ps : List (Tie s)) (d : DataMap)
    (consistent : ∃ f : Frame s d, Valid (withLaws t ps) f) :
    Holds (withLaws t ps) d ↔ Ordinary (dropPoint (reduce t)) d := by
  have h : Holds (withLaws t ps) d ↔ Holds (withFacts t ps) d :=
    exists_congr fun f => and_congr (tie_models ps f) Iff.rfl
  rw [h,separate (g.ties ps)]
  apply and_iff_right
  obtain ⟨f,h⟩ := consistent
  obtain ⟨l,a⟩ := (tie_models ps f).mp h
  exact ⟨_,lawGoal.mpr (((Union.span f).laws _ (g.ties ps)).mpr ⟨Union.equivalence f,l⟩),
    (Union.span f).forward _ _ (g.ties ps).here _ (fun _ => rfl) a,by simp [dropGoal,Required]⟩

end ModalDL.Direct
