import ModalDL.Permutations

/-! Renaming and combining independent role hierarchies. -/
namespace ModalDL.Roles
open DL
variable {s v : Sig}

def rename (f : R s → R v) : Role s → Role v
  | .fwd i => .fwd (f i)
  | .rev i => .rev (f i)
  | .top => .top
  | .bot => .bot

def renameLaw (f : R s → R v) : RoleLaw s → RoleLaw v
  | .incl w r => .incl (w.map (rename f)) (rename f r)
  | .apart a b => .apart (rename f a) (rename f b)

@[simp] theorem inv_rename (f : R s → R v) (r) :
    (rename (s:=s) (v:=v) f r).inv = rename f (Role.inv r) := by cases r <;> rfl

theorem from_rename (f : R s → R v) (r : RoleLaw s) (a : Role v) (w) :
    fromLaw (renameLaw f r) a w ↔
      ∃ i u, fromLaw r i u ∧ a = rename f i ∧ w = u.map (rename f) := by
  cases r with
  | apart => simp [renameLaw,fromLaw]
  | incl rs b =>
    have back : backwards Role.inv (rs.map (rename (v:=v) f)) =
        (backwards Role.inv rs).map (rename f) := by
      simp [backwards,← List.map_reverse,List.map_map,Function.comp_def]
    have aux (c : Role s) : Orient Role.inv (rs.map (rename (v:=v) f)) (rename f c) a w ↔
        ∃ i u, Orient Role.inv rs c i u ∧ a = rename f i ∧ w = u.map (rename f) := by
      simp only [Orient,back,inv_rename]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨_,_,.inl ⟨rfl,rfl⟩,rfl,rfl⟩
        · exact ⟨_,_,.inr ⟨rfl,rfl⟩,rfl,rfl⟩
      · rintro ⟨i,u,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl⟩
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr ⟨rfl,rfl⟩
    cases b with
    | top => simp [renameLaw,rename,fromLaw]
    | fwd i => exact aux (.fwd i)
    | rev i => exact aux (.rev i)
    | bot => exact aux .bot

theorem source_map (f : R s → R v) (rs : List (RoleLaw s)) (a : Role v) (w) :
    source (rs.map (renameLaw f)) a w ↔
      ∃ i u, source rs i u ∧ a = rename f i ∧ w = u.map (rename f) := by
  constructor
  · rintro ⟨r,hr,g⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,u,z,e,a⟩ := (from_rename ..).mp g
    exact ⟨i,u,⟨k,hk,z⟩,e,a⟩
  · rintro ⟨i,u,⟨r,hr,z⟩,rfl,rfl⟩
    exact ⟨_,List.mem_map_of_mem hr,(from_rename ..).mpr ⟨i,u,z,rfl,rfl⟩⟩

theorem source_append (l r : List (RoleLaw s)) (a w) :
    source (l++r) a w ↔ source l a w ∨ source r a w := by
  simp only [source,List.mem_append,or_and_right,exists_or]

def respects (T : Role v → Prop) (p : Role v → Nat) (U : Rules (Role v))
    (a : Role v) (w : List (Role v)) :=
  (∀ b, w = [b] → p b ≤ p a) ∧ Shape U p a w ∧
    (T a → w.length ≤ 1 ∧ ∀ b ∈ w, T b)

theorem transported {S : Role s → Prop} {T : Role v → Prop}
    {p : Role s → Nat} {q : Role v → Nat}
    {rs : List (RoleLaw s)} {U : Rules (Role v)}
    (f : R s → R v) (ord : Ordered Role.inv (source rs) p)
    (simp : Simple Role.inv (source rs) S)
    (rank : ∀ a, q (rename f a) = p a) (ok : ∀ a, T (rename f a) ↔ S a)
    (mem : ∀ r w, source (rs.map (renameLaw f)) r w → U r w)
    {r w} (memr : source (rs.map (renameLaw f)) r w) : respects T q U r w := by
  obtain ⟨a,u,h,rfl,rfl⟩ := (source_map ..).mp memr
  refine ⟨?_,?_,?_⟩
  · intro b e
    cases u with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | cons => simp at e
      | nil =>
        cases e
        rw [rank,rank]
        exact ord.unit _ _ h
  · exact shape_map (rename f) (fun i w g =>
      mem _ _ ((source_map ..).mpr ⟨i,w,g,rfl,rfl⟩))
      (fun i j less => by rw [rank,rank]; exact less) (ord.form _ _ h)
  · intro t
    obtain ⟨l,g⟩ := simp.down _ _ h ((ok a).mp t)
    refine ⟨by rw [List.length_map]; exact l,?_⟩
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact (ok i).mpr (g i hi)

theorem rename_legal {S : Role s → Prop} {T : Role v → Prop} (f : R s → R v)
    (ok : ∀ a, T (rename f a) ↔ S a) {r} (h : legal S r) : legal T (renameLaw f r) := by
  cases r with
  | incl => trivial
  | apart a b => exact ⟨(ok a).mpr h.1,(ok b).mpr h.2⟩

theorem base_of_respects {rs : List (RoleLaw s)} {S : Role s → Prop}
    {p : Role s → Nat} (pi : ∀ a, p (Role.inv a) = p a)
    (si : ∀ a, S (Role.inv a) ↔ S a) (top : ¬S .top) (bot : ¬S .bot)
    (apart : ∀ r ∈ rs, legal S r)
    (all : ∀ a w, source rs a w → respects S p (source rs) a w) : Base rs S :=
  ⟨⟨p,pi,fun a b g => (all b _ g).1 a rfl,fun a w g => (all a w g).2.1⟩,
    ⟨si,fun a w g => (all a w g).2.2⟩,top,bot,apart⟩

end ModalDL.Roles
