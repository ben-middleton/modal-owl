import ModalDL.S5

/-! The isolated equivalence role construction. Names may be used in
actual requirements, outside the scope of either modal operator. -/
namespace ModalDL.Direct
open DL
variable {s : Sig} {d : DataMap}

def more (s : Sig) : Sig := {s with roles := s.roles+1}

def fresh (s : Sig) : Role (more s) := .fwd (Fin.last s.roles)

def old : Role s → Role (more s)
  | .fwd a => .fwd a.castSucc
  | .rev a => .rev a.castSucc
  | .top => .top
  | .bot => .bot

def oldLaw : RoleLaw s → RoleLaw (more s)
  | .incl w a => .incl (w.map old) (old a)
  | .apart a b => .apart (old a) (old b)

def localLaw : RoleLaw s → Prop
  | .incl w a => a ≠ .top ∧ ∀ r ∈ w, r ≠ .top
  | .apart a b => a ≠ .top ∧ b ≠ .top

def allowed : Bool → Expr s → Prop
  | k, .nom _ => k = true
  | k, .neg c => allowed k c
  | k, .conj a b => allowed k a ∧ allowed k b
  | k, .ex r a | k, .ge _ r a => r ≠ .top ∧ allowed k a
  | _, .self r => r ≠ .top
  | _, .modal _ c => allowed false c
  | _, _ => True

structure Fragment (t : Input s) : Prop where
  roles : ∀ r ∈ t.roles, localLaw r
  keys : t.keys = []
  laws : ∀ p ∈ t.sub, allowed false p.1 ∧ allowed false p.2
  here : ∀ c ∈ t.here, allowed true c
  there : ∀ c ∈ t.there, allowed false c

abbrev Out (s : Sig) := Plain (more s) 0

def translate : Expr s → Out s
  | .top => .top
  | .atom i => .atom i
  | .label a => nomatch a
  | .nom a => .nom a
  | .neg c => .neg (translate c)
  | .conj a b => .conj (translate a) (translate b)
  | .ex r c => .ex (old r) (translate c)
  | .ge k r c => .ge k (old r) (translate c)
  | .self r => .self (old r)
  | .data t => .data ⟨t.prop,t.range,t.k⟩
  | .modal .dia c => .ex (fresh s) (translate c)
  | .modal .box c => .only (fresh s) (translate c)

def equivalence (s : Sig) : List (RoleLaw (more s)) :=
  [.incl [] (fresh s), .incl [fresh s] (fresh s).inv,
    .incl [fresh s,fresh s] (fresh s)]

def data : DataLaw s → DataLaw (more s)
  | .sub p q => .sub p q
  | .apart p q => .apart p q
  | .range p k => .range p k

def reduce (t : Input s) : Task (more s) (Out s) where
  roles := equivalence s ++ t.roles.map oldLaw
  datas := t.datas.map data
  sub := t.sub.map fun p => (translate p.1,translate p.2)
  here := t.here.map translate
  there := t.there.map translate

abbrev Model (s : Sig) (d) := Marked (more s) d 0

def eqv (l : Model s d) := ∀ r ∈ equivalence s, r.holds l.loc.rel

def access (l : Model s d) (h : eqv l) : Counterpart.Frame where
  Obj := l.loc.Obj
  rel := l.loc.rel (fresh s)
  refl x := h _ (List.mem_cons_self ..) x x rfl
  symm := by
    intro x y e
    exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) x y ⟨y,e,rfl⟩
  trans := by
    intro x y z e g
    exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      x z ⟨y,e,z,g,rfl⟩

theorem eqv_iff (l : Model s d) :
    eqv l ↔ (∀ x, l.loc.rel (fresh s) x x) ∧
      (∀ x y, l.loc.rel (fresh s) x y → l.loc.rel (fresh s) y x) ∧
      (∀ x y z, l.loc.rel (fresh s) x y → l.loc.rel (fresh s) y z → l.loc.rel (fresh s) x z) := by
  constructor
  · intro h
    exact ⟨(access l h).refl,fun _ _ => (access l h).symm,fun _ _ _ => (access l h).trans⟩
  · rintro ⟨e,g,t⟩ r hr
    simp only [equivalence,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · rintro x y (rfl : x = y)
      exact e x
    · rintro x y ⟨z,h,(rfl : z = y)⟩
      exact g x z h
    · rintro x y ⟨z,h,u,j,(rfl : u = y)⟩
      exact t x z u h j

structure Span (f : Frame s d) (l : Model s d) where
  put : ∀ w, (f.loc w).Obj → l.loc.Obj
  inj : ∀ w x y, put w x = put w y → x = y
  all : ∀ y, ∃ w x, put w x = y
  actual : ∀ a, put f.point ((f.loc f.point).name a) = l.loc.name a
  atoms : ∀ i w x, l.loc.atom i (put w x) ↔ (f.loc w).atom i x
  rows : ∀ w x, l.loc.row (put w x) = (f.loc w).row x
  rel : ∀ r, r ≠ Role.top → ∀ w x y,
    l.loc.rel (old r) (put w x) (put w y) ↔ (f.loc w).rel r x y
  inside : ∀ r, r ≠ Role.top → ∀ w x y,
    l.loc.rel (old r) (put w x) y → ∃ z, put w z = y
  forth : ∀ w x v y, f.id w x = f.id v y → l.loc.rel (fresh s) (put w x) (put v y)
  back : ∀ w x z, l.loc.rel (fresh s) (put w x) z → ∃ v y, f.id w x = f.id v y ∧ put v y = z

namespace Span
variable {f : Frame s d} {l : Model s d} (e : Span f l)

theorem truth (c : Expr s) (k) (g : allowed k c) (w x) (p : k = true → w = f.point) :
    plain l (translate c) (e.put w x) ↔ eval f c w x := by
  induction c generalizing k w x with
  | top => rfl
  | label i => exact nomatch i
  | atom i => exact e.atoms i w x
  | nom a =>
    have eq := p g
    subst w
    change e.put f.point x = l.loc.name a ↔ x = _
    rw [← e.actual]
    exact ⟨e.inj _ _ _,congrArg _⟩
  | neg c ih => exact not_congr (ih k g w x p)
  | conj a b ih jh => exact and_congr (ih k g.1 w x p) (jh k g.2 w x p)
  | data u =>
    simp only [translate,eval,plain,Test.holds,e.rows]
  | self r => exact e.rel r g w x x
  | ge n r a ih =>
    refine Iff.symm (count_transport (a:=fun y => (f.loc w).rel r x y ∧ eval f a w y)
      (b:=fun y => l.loc.rel (old r) (e.put w x) y ∧ plain l (translate a) y)
      n (e.put w) (e.inj w) (fun y =>
        and_congr (e.rel r g.1 w x y).symm (ih k g.2 w y p).symm) ?_)
    exact fun y hy => e.inside r g.1 w x y hy.1
  | ex r a ih =>
    constructor
    · rintro ⟨y,b,h⟩
      obtain ⟨z,rfl⟩ := e.inside r g.1 w x y b
      exact ⟨z,(e.rel r g.1 ..).mp b,(ih k g.2 w z p).mp h⟩
    · rintro ⟨y,b,h⟩
      exact ⟨_,(e.rel r g.1 ..).mpr b,(ih k g.2 w y p).mpr h⟩
  | modal a c ih =>
    have step (v y) := ih false (show allowed false c from by cases a <;> exact g)
      v y (by simp)
    cases a with
    | dia =>
      constructor
      · rintro ⟨z,r,g⟩
        obtain ⟨v,y,a,rfl⟩ := e.back w x z r
        exact ⟨v,y,a,(step v y).mp g⟩
      · rintro ⟨v,y,a,g⟩
        exact ⟨_,e.forth w x v y a,(step v y).mpr g⟩
    | box =>
      constructor
      · intro h v y a
        apply (step v y).mp
        exact Classical.byContradiction (fun g => h ⟨_,e.forth w x v y a,g⟩)
      · rintro h ⟨z,r,g⟩
        obtain ⟨v,y,a,rfl⟩ := e.back w x z r
        exact g ((step v y).mpr (h v y a))

end Span
end ModalDL.Direct
