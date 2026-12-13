import ModalDL.Direct.Rigid
import ModalDL.Shortcut

/-! Embed ordinary models in a disjoint union. Name tests are local
only in the component that supplies the interpretation of the names.
The fresh counterpart property is an ordinary role in this union. -/
namespace ModalDL.Direct
open DL
variable {s : Sig} {d : DataMap}

structure Component (a b : Marked s d 0) (names : Bool) where
  put : a.loc.Obj → b.loc.Obj
  inj : ∀ x y, put x = put y → x=y
  named : names=true → ∀ i, put (a.loc.name i) = b.loc.name i
  atom : ∀ i x, b.loc.atom i (put x) ↔ a.loc.atom i x
  data : ∀ x, b.loc.row (put x) = a.loc.row x
  edge : ∀ r, r ≠ Role.top → ∀ x y, b.loc.rel r (put x) (put y) ↔ a.loc.rel r x y
  closed : ∀ r, r ≠ Role.top → ∀ x y, b.loc.rel r (put x) y → ∃ z, put z=y

namespace Component
variable {a b : Marked s d 0} {k : Bool} (e : Component a b k)

def localTerm (k : Bool) : Plain s 0 → Prop
  | .nom _ => k = true
  | .neg c => localTerm k c
  | .conj a b => localTerm k a ∧ localTerm k b
  | .ex r a | .ge _ r a => r ≠ .top ∧ localTerm k a
  | .self r => r ≠ .top
  | _ => True

theorem old_ne_top (r : Role s) (h : r ≠ .top) : old r ≠ .top := by
  cases r <;> simp_all [old]

theorem translated (c : Expr s) (u : Bool) (h : allowed u c) (g : u=true → k=true) :
    localTerm k (translate c) := by
  induction c generalizing u with
  | label i => exact nomatch i
  | nom => exact g h
  | neg _ ih => exact ih u h g
  | conj _ _ ih jh => exact ⟨ih u h.1 g,jh u h.2 g⟩
  | ex r _ ih | ge _ r _ ih => exact ⟨old_ne_top r h.1,ih u h.2 g⟩
  | self r => exact old_ne_top r h
  | modal m _ ih => cases m <;> exact ⟨by simp [fresh],ih false h (by simp)⟩
  | _ => trivial

theorem formula (c : Plain s 0) (h : localTerm k c) (x) :
    plain b c (e.put x) ↔ plain a c x := by
  induction c generalizing x with
  | top => rfl
  | atom i => exact e.atom i x
  | nom i =>
    simp only [plain,← e.named h]
    exact ⟨e.inj _ _,congrArg _⟩
  | label i => exact Fin.elim0 i
  | modal i => exact nomatch i
  | neg _ ih => exact not_congr (ih h _)
  | conj _ _ ih jh => exact and_congr (ih h.1 _) (jh h.2 _)
  | self r => exact e.edge r h ..
  | data => simp only [plain,e.data]
  | ge n r c ih =>
    exact (count_transport (a:=fun y => a.loc.rel r x y ∧ plain a c y)
      (b:=fun y => b.loc.rel r (e.put x) y ∧ plain b c y) n e.put e.inj
      (fun y => and_congr (e.edge r h.1 x y).symm (ih h.2 y).symm)
      (fun y hy => e.closed r h.1 _ y hy.1)).symm
  | ex r c ih =>
    constructor
    · rintro ⟨y,p,q⟩
      obtain ⟨z,rfl⟩ := e.closed r h.1 _ y p
      exact ⟨z,(e.edge r h.1 ..).mp p,(ih h.2 z).mp q⟩
    · rintro ⟨y,p,q⟩
      exact ⟨_,(e.edge r h.1 ..).mpr p,(ih h.2 y).mpr q⟩

theorem path (rs) (hr : ∀ r ∈ rs, r ≠ .top) (x y)
    (p : walk b.loc.rel rs (e.put x) y) :
    ∃ z, e.put z=y ∧ walk a.loc.rel rs x z := by
  induction rs generalizing x with
  | nil => exact ⟨_,p,rfl⟩
  | cons r rs ih =>
    have g := hr r (List.mem_cons_self ..)
    obtain ⟨v,p,q⟩ := p
    obtain ⟨z,rfl⟩ := e.closed r g _ v p
    obtain ⟨u,f,t⟩ := ih (fun _ h => hr _ (List.mem_cons_of_mem _ h)) z q
    exact ⟨u,f,z,(e.edge r g ..).mp p,t⟩

theorem role (r : RoleLaw s) (h : localLaw r) (v : r.holds a.loc.rel) (x y) :
    match r with
    | .incl w t => walk b.loc.rel w (e.put x) y → b.loc.rel t (e.put x) y
    | .apart u t => b.loc.rel u (e.put x) y → b.loc.rel t (e.put x) y → False := by
  cases r with
  | incl w t =>
    intro p
    obtain ⟨z,rfl,q⟩ := e.path w h.2 x y p
    exact (e.edge t h.1 ..).mpr (v x z q)
  | apart u t =>
    intro p q
    obtain ⟨z,rfl⟩ := e.closed u h.1 x _ p
    exact v x z ((e.edge u h.1 ..).mp p) ((e.edge t h.2 ..).mp q)

include e in
theorem requirements (cs : List (Plain s 0)) (ok : ∀ c ∈ cs, localTerm k c)
    (g : Required (plain a) cs) : Required (plain b) cs := by
  intro c hc
  obtain ⟨x,h⟩ := g c hc
  exact ⟨_,(e.formula c (ok c hc) x).mpr h⟩

end Component
end ModalDL.Direct
