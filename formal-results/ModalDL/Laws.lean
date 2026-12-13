import ModalDL.Key

/-! Relativize the universal role to one address. An inclusion with
universal head is tautological and generates no role inclusion. -/
namespace ModalDL.Target
open DL
variable {s : Sig} {m : Nat} {d : DataMap}

def roleRule : RoleLaw s → Ax s m
  | .incl _ .top => .sub .top .top
  | .incl rs r => .incl (rs.map relabel) (relabel r)
  | .apart r u => .apart (relabel r) (relabel u)

def subRules (t : Flat s m) : Theory s m :=
  (t.task.sub.map fun p => .sub (translate p.1) (translate p.2)) ++
  (List.finRange m).map (fun i => .sub (translate (t.body i)) (flag i))

def wanted (cs : List (Plain s m)) : Ax s m :=
  .nonempty (.both centre (.every (cs.map fun c => .some (.fwd .zone) (translate c))))

def Present (l : Model s m d) (w : Center l) (cs : List (Plain s m)) :=
  ∀ c ∈ cs, l.atC (.some (.fwd .zone) (translate c)) w.val

theorem wanted_iff (l : Model s m d) (cs : List (Plain s m)) :
    l.holds (wanted cs) ↔ ∃ w, Present l w cs := by
  simp only [wanted,Model.holds,Model.atC,centre,every_map]
  exact ⟨fun ⟨x,a,h⟩ => ⟨⟨x,a⟩,h⟩,fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩⟩

@[simp] theorem bit_true (l : Model s m d) (x) (i) :
    l.bits x i = true ↔ l.atC (flag i) x := by simp [Model.bits,flag,Model.atC]

variable {t : Flat s m} {l : Model s m d} {w : Center l} {u : Marked s d m}

theorem Layout.path (h : Layout l) (rs : List (Role s)) (x y)
    (g : walk l.rel (rs.map relabel) x y) : l.code x = l.code y := by
  induction rs generalizing x with
  | nil => exact congrArg l.code (show x = y from g)
  | cons r rs ih =>
    obtain ⟨z,hz,rst⟩ := g
    exact (h.inside r x z hz).trans (ih z rst)

def On (l : Model s m d) (w : Center l) (r : RoleLaw s) : Prop :=
  match r with
  | .incl rs a => ∀ x y, l.code x = l.code w.val →
      walk l.rel (rs.map relabel) x y → l.rel (relabel a) x y
  | .apart a b => ∀ x y, l.code x = l.code w.val →
      l.rel (relabel a) x y → l.rel (relabel b) x y → False

theorem Layout.locate (h : Layout l) (x) : ∃ w : Center l, l.code x = l.code w.val := by
  obtain ⟨z,hz,c⟩ := h.home x
  exact ⟨⟨z,c⟩,h.sameHome hz⟩

theorem roles_iff (h : Layout l) (r : RoleLaw s) :
    l.holds (roleRule r) ↔ ∀ w, On l w r := by
  cases r with
  | incl rs a =>
    have tr : (∀ x y, walk l.rel (rs.map relabel) x y → l.rel (relabel a) x y) ↔
        ∀ w, On l w (.incl rs a) := by
      constructor
      · exact fun f w x y _ g => f x y g
      · intro f x y g
        obtain ⟨w,hx⟩ := h.locate x
        exact f w x y hx g
    cases a with
    | top =>
      exact (iff_of_true (fun _ z => z) (fun x y g => (h.zone_iff x y).mpr (h.path rs x y g))).trans tr
    | _ => exact tr
  | apart a b =>
    constructor
    · exact fun f w x y _ => f x y
    · intro f x y
      obtain ⟨w,hx⟩ := h.locate x
      exact f w x y hx

def AtPoint (t : Flat s m) (l : Model s m d) (x : l.Obj) :=
  (∀ p ∈ t.task.sub, l.atC (translate p.1) x → l.atC (translate p.2) x) ∧
  (∀ i, l.atC (translate (t.body i)) x → l.bits x i = true)

theorem sub_iff (l : Model s m d) (t : Flat s m) :
    l.sat (subRules t) ↔ ∀ x, AtPoint t l x := by
  simp only [subRules,sat_append,sat_map,fin_mem,forall_const,Model.holds,AtPoint,bit_true]
  exact ⟨fun h x => ⟨fun p hp => h.1 p hp x,fun i => h.2 i x⟩,
    fun h => ⟨fun p hp x => (h x).1 p hp,fun i x => (h x).2 i⟩⟩

namespace Slice
variable (e : Slice t l w u) (h : Layout l)
include e h

theorem role (r : RoleLaw s) : On l w r ↔ r.holds u.loc.rel := by
  cases r with
  | incl rs a =>
    constructor
    · exact fun f x y g => (e.rel_iff h ..).mp
        (f _ _ (e.atWorld x) ((e.path_iff h rs x y).mpr g))
    · intro f x y hx p
      obtain ⟨x,rfl⟩ := e.onto x hx
      obtain ⟨y,rfl⟩ := e.onto y ((h.path rs _ y p).symm.trans hx)
      exact (e.rel_iff h ..).mpr (f x y ((e.path_iff h ..).mp p))
  | apart a b =>
    constructor
    · exact fun f x y p q => f _ _ (e.atWorld x)
        ((e.rel_iff h a x y).mpr p) ((e.rel_iff h b x y).mpr q)
    · intro f x y hx p q
      obtain ⟨x,rfl⟩ := e.onto x hx
      obtain ⟨y,rfl⟩ := e.onto y ((h.inside a _ y p).symm.trans hx)
      exact f x y ((e.rel_iff h ..).mp p) ((e.rel_iff h ..).mp q)

theorem point (x) :
    AtPoint t l (e.put x) ↔
      (∀ p ∈ t.task.sub, plain u p.1 x → plain u p.2 x) ∧
      ∀ i, plain u (t.body i) x → u.bits x i = true := by
  apply and_congr
  · apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have left : Covered t p.1 := cover_root (by
      simp only [Task.roots,List.mem_append]
      exact Or.inl (Or.inr (Or.inl (List.mem_map_of_mem hp))))
    have right : Covered t p.2 := cover_root (by
      simp only [Task.roots,List.mem_append]
      exact Or.inl (Or.inr (Or.inr (List.mem_map_of_mem hp))))
    rw [e.formula h _ left,e.formula h _ right]
  · apply forall_congr'
    intro i
    rw [e.formula h _ (cover_body t i),e.labels x]

theorem present (cs : List (Plain s m)) (hc : ∀ c ∈ cs, c ∈ t.task.roots) :
    Present l w cs ↔ Required (plain u) cs := by
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hmem
  have ce := e.formula h c (cover_root (hc c hmem))
  constructor
  · rintro ⟨y,hy,p⟩
    obtain ⟨x,rfl⟩ := e.onto y ((h.zone_iff _ _).mp hy).symm
    exact ⟨x,(ce _).mp p⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,(h.zone_iff _ _).mpr (e.atWorld x).symm,(ce _).mpr hx⟩

end Slice
end ModalDL.Target
