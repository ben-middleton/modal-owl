import ModalDL.Direct

namespace ModalDL.Direct
open DL
variable {s : Sig} {d : DataMap} {f : Frame s d} {l : Model s d}

namespace Span
variable (e : Span f l)

theorem path (rs) (hr : ∀ r ∈ rs, r ≠ .top) (w x y) :
    walk l.loc.rel (rs.map old) (e.put w x) y ↔
      ∃ z, e.put w z = y ∧ walk (f.loc w).rel rs x z := by
  induction rs generalizing x with
  | nil =>
    simp [walk]
  | cons r rs ih =>
    have h := hr _ (List.mem_cons_self ..)
    have j := ih (fun _ g => hr _ (List.mem_cons_of_mem _ g))
    constructor
    · rintro ⟨v,p,q⟩
      obtain ⟨z,rfl⟩ := e.inside _ h _ _ _ p
      obtain ⟨u,rfl,a⟩ := (j z).mp q
      exact ⟨u,rfl,z,(e.rel _ h ..).mp p,a⟩
    · rintro ⟨z,rfl,v,p,q⟩
      exact ⟨_,(e.rel _ h ..).mpr p,(j v).mpr ⟨z,rfl,q⟩⟩

include e
theorem roles (r : RoleLaw s) (h : localLaw r) :
    (oldLaw r).holds l.loc.rel ↔ ∀ w, r.holds (f.loc w).rel := by
  cases r with
  | incl rs a =>
    constructor
    · intro g w x y p
      exact (e.rel a h.1 w x y).mp (g _ _ ((e.path rs h.2 w x _).mpr ⟨y,rfl,p⟩))
    · intro g x y p
      obtain ⟨w,x,rfl⟩ := e.all x
      obtain ⟨z,rfl,q⟩ := (e.path rs h.2 w x y).mp p
      exact (e.rel a h.1 ..).mpr (g w _ _ q)
  | apart a b =>
    constructor
    · exact fun g w x y p q => g _ _ ((e.rel a h.1 w x y).mpr p) ((e.rel b h.2 w x y).mpr q)
    · intro g x y p q
      obtain ⟨w,x,rfl⟩ := e.all x
      obtain ⟨z,rfl⟩ := e.inside a h.1 w x y p
      exact g w _ _ ((e.rel a h.1 ..).mp p) ((e.rel b h.2 ..).mp q)

theorem rows_iff (r : DataLaw s) (w x) :
    (data r).holds d (l.loc.row (e.put w x)) ↔ r.holds d ((f.loc w).row x) := by
  rw [e.rows]
  cases r <;> rfl

theorem laws (t : Input s) (z : Fragment t) :
    Laws (reduce t) l.loc (plain l) ↔ eqv l ∧ ∀ w, Laws t (f.loc w) (view f w) := by
  constructor
  · intro h
    refine ⟨fun r g => h.roles _ (List.mem_append_left _ g),fun w => ⟨?_,?_,?_,?_⟩⟩
    · intro r hr
      exact (e.roles r (z.roles r hr)).mp
        (h.roles _ (List.mem_append_right _ (List.mem_map_of_mem hr))) w
    · intro x b hb
      exact (e.rows_iff b w x).mp (h.datas _ _ (List.mem_map_of_mem (f:=data) hb))
    · intro p hp x g
      let fn := fun p : Expr s × Expr s => (translate p.1,translate p.2)
      exact (e.truth _ _ (z.laws _ hp).2 w x (by simp)).mp
        (h.sub _ (List.mem_map_of_mem (f:=fn) hp) _ ((e.truth _ _ (z.laws _ hp).1 w x (by simp)).mpr g))
    · simp [z.keys]
  · rintro ⟨r,g⟩
    refine ⟨?_,?_,?_,by simp [reduce]⟩
    · intro a ha
      rcases List.mem_append.mp ha with a'|a'
      · exact r a a'
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a'
        exact (e.roles _ (z.roles b hb)).mpr (fun w => (g w).roles _ hb)
    · intro y a ha
      obtain ⟨w,x,rfl⟩ := e.all y
      change a ∈ t.datas.map data at ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (e.rows_iff b w x).mpr ((g w).datas _ _ hb)
    · intro p hp y hy
      obtain ⟨w,x,rfl⟩ := e.all y
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      exact (e.truth _ _ (z.laws _ hb).2 w x (by simp)).mpr
        ((g w).sub _ hb x ((e.truth _ _ (z.laws _ hb).1 w x (by simp)).mp hy))

theorem forward (cs : List (Expr s)) (k) (ok : ∀ c ∈ cs, allowed k c)
    (w) (hw : k = true → w = f.point) (h : Required (view f w) cs) :
    Required (plain l) (cs.map translate) := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,hx⟩ := h c hc
  exact ⟨_,(e.truth _ _ (ok c hc) w x hw).mpr hx⟩

theorem backward (onto : ∀ y, ∃ x, e.put f.point x = y)
    (cs : List (Expr s)) (k) (ok : ∀ c ∈ cs, allowed k c)
    (h : Required (plain l) (cs.map translate)) : Required (view f f.point) cs := by
  intro c hc
  obtain ⟨y,hy⟩ := h _ (List.mem_map_of_mem hc)
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨_,(e.truth _ _ (ok c hc) _ x (fun _ => rfl)).mp hy⟩

end Span
end ModalDL.Direct
