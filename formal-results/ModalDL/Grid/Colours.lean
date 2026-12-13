import ModalDL.Grid.Coordinates

/-! Negative constraints forbid every unsuitable colour. No assumption
that a model chooses exactly one colour is necessary. Any choice at
each block start gives a tiling. -/
namespace ModalDL.Grid
open F
variable {g : Site} {a : Nat} {t : Tiles} {w : List Bool}

def Tiles.allows (t : Tiles) (cs : List Nat) : F :=
  neg (paints (t.palette.filter fun c => decide (c ∉ cs)))

def Site.allowed (g : Site) (t : Tiles) (cs : List Nat) (x : g.X) :=
  ∀ c ∈ t.palette, g.label (.tile c) x → c ∈ cs

theorem allows_iff (x : g.X) (cs) :
    g.truth (t.allows cs) x ↔ g.allowed t cs x := by
  simp only [Tiles.allows,Site.truth,F.paints_iff,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro n c h l
    exact Classical.byContradiction fun k => n ⟨c,⟨h,k⟩,l⟩
  · rintro s ⟨c,⟨h,k⟩,l⟩
    exact k (s c h l)

def afterBlock (p : F) (d : Bool) (q : F) := far p (.only (some d) q)

def neighbours (t : Tiles) (c : Nat) :=
  let p := atom (.tile c)
  [far (.both (.atom .start) p) p,
   now (.both (.atom .finish) p) (.only (some false) (t.allows (t.next false c))),
   now (.both (.atom .finish) p) (.only (some true) (t.allows (t.next true c)))]

def frame (t : Tiles) :=
  [now (.atom .start) (.paints t.palette),
   now .goal (.atom .west),
   afterBlock (.atom .west) true (.atom .west),
   now (.atom .west) (t.allows t.west),
   now (.both (.atom .finish) (.high false)) (t.allows t.east),
   now (.both (.atom .finish) (.high true)) (t.allows t.south),
   now (.atom (.input false)) (t.allows (t.first false)),
   now (.atom (.input true)) (t.allows (t.first true)),
   now (.atom .blank) (t.allows t.blank)] ++ t.palette.flatMap (neighbours t)

def indexRules (i : Nat) (b : Bool) :=
  [now (.atom (.index i)) (.atom (.input b)),
   afterBlock (.atom (.index i)) false (.atom (.index (i+1)))]

def initial (w : List Bool) :=
  [now .goal (.atom (.index 0)),now (.atom (.index w.length)) (.atom .blank),
   afterBlock (.atom .blank) false (.atom .blank)] ++
  (List.finRange w.length).flatMap (fun i => indexRules i.val (w.get i))

def rules (t : Tiles) (w : List Bool) := shape ++ frame t ++ initial w

namespace Site
variable (g : Site)

def transmit (a : Nat) (p : Mark) (d : Bool) (q : Mark) :=
  ∀ x, g.label p x → ∀ y, Line g.track a x y → ∀ z, g.move d y z → g.label q z

abbrev starts (x : g.X) := g.label .start x ∧ g.label .origin x

structure Paint (a : Nat) (t : Tiles) (c : Nat) : Prop where
  endMark : ∀ x, g.label .start x → g.label (.tile c) x →
    ∀ y, Line g.track a x y → g.label (.tile c) y
  next : ∀ d x, g.label .finish x → g.label (.tile c) x →
    ∀ z, g.move d x z → g.allowed t (t.next d c) z

structure Frame (a : Nat) (t : Tiles) : Prop where
  choose : ∀ x, g.label .start x → ∃ c ∈ t.palette, g.label (.tile c) x
  first : ∀ x, g.starts x → g.label .west x
  down : g.transmit a .west true .west
  left : ∀ x, g.label .west x → g.allowed t t.west x
  right : ∀ x, g.label .finish x → g.atEnd false x → g.allowed t t.east x
  bottom : ∀ x, g.label .finish x → g.atEnd true x → g.allowed t t.south x
  input : ∀ b x, g.label (.input b) x → g.allowed t (t.first b) x
  blank : ∀ x, g.label .blank x → g.allowed t t.blank x
  paint : ∀ c ∈ t.palette, g.Paint a t c

structure Initial (a : Nat) (w : List Bool) : Prop where
  first : ∀ x, g.starts x → g.label (.index 0) x
  empty : ∀ x, g.label (.index w.length) x → g.label .blank x
  rest : g.transmit a .blank false .blank
  set : ∀ i : Fin w.length, ∀ x, g.label (.index i.val) x → g.label (.input (w.get i)) x
  next : ∀ i : Fin w.length, g.transmit a (.index i.val) false (.index (i.val+1))

theorem paint_iff (c) : g.accepts a (neighbours t c) ↔ g.Paint a t c := by
  simp only [Site.accepts,neighbours,List.forall_mem_cons,nil_iff,and_true,far_iff,now_iff,
    F.only_iff,allows_iff,truth]
  constructor
  · rintro ⟨p,q,r⟩
    exact ⟨fun x e h => p x ⟨e,h⟩,fun
      | false => fun x e h => q x ⟨e,h⟩
      | true => fun x e h => r x ⟨e,h⟩⟩
  · intro h
    exact ⟨fun x l => h.endMark x l.1 l.2,
      fun x l => h.next false x l.1 l.2,fun x l => h.next true x l.1 l.2⟩

theorem frame_iff : g.accepts a (frame t) ↔ g.Frame a t := by
  rw [frame,accepts_append]
  have e : g.accepts a (t.palette.flatMap (neighbours t)) ↔
      ∀ c ∈ t.palette, g.Paint a t c := by
    simp only [← g.paint_iff,Site.accepts,List.forall_mem_flatMap]
  rw [e]
  simp only [Site.accepts,List.forall_mem_cons,nil_iff,and_true,afterBlock,far_iff,now_iff,
    F.only_iff,F.paints_iff,allows_iff,F.goal,F.high,truth]
  constructor
  · rintro ⟨⟨p,q,r,s,u,v,l,k,b⟩,z⟩
    exact ⟨p,q,r,s,fun x h j => u x ⟨h,j⟩,fun x h j => v x ⟨h,j⟩,
      fun | false => l | true => k,b,z⟩
  · intro h
    exact ⟨⟨h.choose,h.first,h.down,h.left,fun x e => h.right x e.1 e.2,
      fun x e => h.bottom x e.1 e.2,h.input false,h.input true,h.blank⟩,h.paint⟩

theorem initial_iff : g.accepts a (initial w) ↔ g.Initial a w := by
  simp only [initial,Site.accepts,List.forall_mem_append,List.forall_mem_flatMap,indexRules,
    List.forall_mem_cons,nil_iff,and_true,DL.fin_mem,true_implies,afterBlock,
    far_iff,now_iff,F.only_iff,F.goal,truth]
  constructor
  · rintro ⟨⟨p,q,r⟩,s⟩
    exact ⟨p,q,r,fun i => (s i).1,fun i => (s i).2⟩
  · intro h
    exact ⟨⟨h.first,h.empty,h.rest⟩,fun i => ⟨h.set i,h.next i⟩⟩

theorem rules_iff : g.accepts a (rules t w) ↔ (g.Shape a ∧ g.Frame a t) ∧ g.Initial a w := by
  rw [rules,accepts_append,accepts_append,shape_iff,frame_iff,initial_iff]

end Site
end ModalDL.Grid
