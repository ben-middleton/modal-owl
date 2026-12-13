import ModalDL.Layout

/-! An address class is a complete local object domain. A slice need
only agree with target data rows on the tests actually read by the
input. The key obligations will be checked on the recovered rows. -/

namespace ModalDL.Target
open DL Address
variable {s : Sig} {m : Nat} {d : DataMap}

def tests : Plain s m → List (Test s)
  | .conj a b => tests a ++ tests b
  | .ex _ c | .neg c | .ge _ _ c => tests c
  | .data t => [t]
  | _ => []

def observed (t : Flat s m) :=
  (t.task.roots ++ (List.finRange m).map t.body).flatMap tests

def Covered (t : Flat s m) (c : Plain s m) := ∀ u ∈ tests c, u ∈ observed t

theorem cover_root {t : Flat s m} {c} (h : c ∈ t.task.roots) : Covered t c :=
  fun _ hu => List.mem_flatMap.mpr ⟨c,List.mem_append_left _ h,hu⟩

theorem cover_body (t : Flat s m) (i : Fin m) : Covered t (t.body i) :=
  fun _ hu => List.mem_flatMap.mpr ⟨_,List.mem_append_right _ (List.mem_map_of_mem (fin_mem i)),hu⟩

def ask (F : P s → Data s) (j : Test s) : C s m := .data j.k (F j.prop) j.range

def translate : Plain s m → C s m
  | .top => .top
  | .atom i => .atom (.old i)
  | .label i => flag i
  | .nom a => tag a
  | .neg c => .neg (translate c)
  | .conj a b => .both (translate a) (translate b)
  | .ex r c => .some (relabel r) (translate c)
  | .ge k r c => .ge k (relabel r) (translate c)
  | .self r => .self (relabel r)
  | .data t => ask main t
  | .modal a _ => nomatch a

def Model.row (l : Model s m d) (x : l.Obj) (F : P s → Data s) : Row s d :=
  fun p v => l.dat (F p) x v

noncomputable def Model.bits (l : Model s m d) (x : l.Obj) : Bits m := by
  classical
  exact fun i => decide (l.unary (.label i) x)

abbrev Center (l : Model s m d) := {x : l.Obj // l.unary .centre x}

structure Slice (t : Flat s m) (l : Model s m d) (w : Center l) (a : Marked s d m) where
  put : a.loc.Obj → l.Obj
  inj : ∀ x y, put x = put y → x = y
  atWorld : ∀ x, l.code (put x) = l.code w.val
  onto : ∀ y, l.code y = l.code w.val → ∃ x, put x = y
  names : ∀ i, l.edge (.spoke i) w.val (put (a.loc.name i))
  atoms : ∀ i x, l.unary (.old i) (put x) ↔ a.loc.atom i x
  labels : ∀ x, l.bits (put x) = a.bits x
  edges : ∀ r x y, l.edge (.old r) (put x) (put y) ↔ a.loc.edges r x y
  data : ∀ x u, u ∈ observed t → (Test.holds d (l.row (put x) main) u ↔ u.holds d (a.loc.row x))

namespace Slice
variable {t : Flat s m} {l : Model s m d} {w : Center l} {a : Marked s d m}
    (e : Slice t l w a) (h : Layout l)
include h

theorem name_iff (i : Person s) (x) :
    l.atC (tag i) (e.put x) ↔ x = a.loc.name i := by
  constructor
  · rintro ⟨y,b,_⟩
    have eq := h.centres (h.source i y _ b) w.property ((h.sameSpoke b).trans (e.atWorld x))
    subst y
    exact e.inj _ _ (h.unique i _ _ _ b (e.names i))
  · rintro rfl
    exact ⟨w.val,e.names i,trivial⟩

theorem rel_iff (r : Role s) (x y) :
    l.rel (relabel r) (e.put x) (e.put y) ↔ a.loc.rel r x y := by
  cases r with
  | fwd i => exact e.edges i x y
  | rev i => exact e.edges i y x
  | bot => exact Iff.rfl
  | top => exact iff_of_true ((h.zone_iff _ _).mpr ((e.atWorld x).trans (e.atWorld y).symm)) trivial

theorem spoke_iff (i : Person s) (p : C s m) :
    l.atC (.some (.fwd (.spoke i)) p) w.val ↔ l.atC p (e.put (a.loc.name i)) := by
  constructor
  · rintro ⟨x,j,hx⟩
    exact (h.unique i w.val x _ j (e.names i)) ▸ hx
  · exact fun g => ⟨_,e.names i,g⟩

theorem ex_iff (r : Role s) (p : C s m) (x) :
    l.atC (.some (relabel r) p) (e.put x) ↔ ∃ y, a.loc.rel r x y ∧ l.atC p (e.put y) := by
  constructor
  · rintro ⟨y,g,u⟩
    obtain ⟨z,rfl⟩ := e.onto y ((h.inside _ _ _ g).symm.trans (e.atWorld x))
    exact ⟨z,(e.rel_iff h r _ _).mp g,u⟩
  · rintro ⟨y,g,u⟩
    exact ⟨_,(e.rel_iff h r _ _).mpr g,u⟩

theorem formula (c : Plain s m) (hc : Covered t c) (x) :
    l.atC (translate c) (e.put x) ↔ plain a c x := by
  induction c generalizing x with
  | top => rfl
  | atom i => exact e.atoms i x
  | label i =>
    change l.unary (.label i) (e.put x) ↔ a.bits x i = true
    rw [← e.labels x]
    simp [Model.bits]
  | nom i => exact e.name_iff h i x
  | neg c ih => exact not_congr (ih hc x)
  | conj b c ih jh =>
    exact and_congr
      (ih (fun _ g => hc _ (List.mem_append_left _ g)) x)
      (jh (fun _ g => hc _ (List.mem_append_right _ g)) x)
  | ex r c ih =>
    exact (e.ex_iff h r (translate c) x).trans (exists_congr fun y => and_congr Iff.rfl (ih hc y))
  | ge k r c ih =>
    refine Iff.symm (count_transport (a:=fun y => a.loc.rel r x y ∧ plain a c y)
      (b:=fun y => l.rel (relabel r) (e.put x) y ∧ l.atC (translate c) y)
      k e.put e.inj (fun y => and_congr (e.rel_iff h r x y).symm (ih hc y).symm) ?_)
    exact fun y hy => e.onto y ((h.inside r _ _ hy.1).symm.trans (e.atWorld x))
  | self r => exact e.rel_iff h r _ _
  | data j => exact e.data x j (hc _ (List.mem_singleton_self _))
  | modal u => exact nomatch u

theorem path_iff (rs : List (Role s)) (x y) :
    walk l.rel (rs.map relabel) (e.put x) (e.put y) ↔ walk a.loc.rel rs x y := by
  induction rs generalizing x with
  | nil => exact ⟨e.inj x y,congrArg e.put⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨v,rv,vy⟩
      obtain ⟨z,rfl⟩ := e.onto v ((h.inside r _ _ rv).symm.trans (e.atWorld x))
      exact ⟨z,(e.rel_iff h ..).mp rv,(ih _).mp vy⟩
    · rintro ⟨z,rz,zy⟩
      exact ⟨_,(e.rel_iff h ..).mpr rz,(ih _).mpr zy⟩

end Slice
end ModalDL.Target
