import ModalDL.Grid.Syntax

namespace ModalDL.Grid
open F
variable {g : Site} {a : Nat}

def spine :=
  [now .top (.some none .top),
   far (.atom .start) (.atom .finish),
   now (.atom .finish) (.neg (.atom .sink)),
   now (.atom .finish) (.only none (.atom .sink)),
   now (.atom .sink) (.only none (.atom .sink)),
   now (.neg (.atom .sink)) (.unique none),
   now (.both (.atom .finish) (.both (.high false) (.high true))) .corner,
   now (.atom .origin) (.only none (.atom .origin))]

def counter (d : Bool) :=
  let b := atom (.digit d)
  let c := atom (.carryIn d)
  [now (.atom .origin) (.neg b),
   now (.atom .start) c,
   now (.both (.atom .finish) (.neg (.high d))) (.some (some d) (.atom .start)),
   now .top (.unique (some d))] ++
  copies (high d) none c ++ transmits (.different b c) d b ++ transmits b (!d) b

def shape := spine ++ counter false ++ counter true

namespace Site
variable (g : Site)

abbrev track := g.edge none
abbrev move (d : Bool) := g.edge (some d)
abbrev atEnd (d) (x) := g.label (.digit d) x ∧ g.label (.carryIn d) x
abbrev live (x) := ¬g.label .sink x

structure Spine (a : Nat) : Prop where
  more : ∀ x, ∃ y, g.track x y
  finish : ∀ x, g.label .start x → ∀ y, Line g.track a x y → g.label .finish y
  alive : ∀ x, g.label .finish x → g.live x
  stop : ∀ x, g.label .finish x → ∀ y, g.track x y → g.label .sink y
  sink : ∀ x, g.label .sink x → ∀ y, g.track x y → g.label .sink y
  back : ∀ x, g.live x → ∀ y z, g.track y x → g.track z x → y = z
  anchor : ∀ x, g.label .finish x → g.atEnd false x → g.atEnd true x → x = g.anchor
  origin : ∀ x, g.label .origin x → ∀ y, g.track x y → g.label .origin y

structure Counter (a : Nat) (d : Bool) : Prop where
  zero : ∀ x, g.label .origin x → ¬g.label (.digit d) x
  first : ∀ x, g.label .start x → g.label (.carryIn d) x
  step : ∀ x, g.label .finish x → ¬g.atEnd d x → ∃ y, g.move d x y ∧ g.label .start y
  back : ∀ x y z, g.move d y x → g.move d z x → y = z
  carry : ∀ x y, g.track x y → g.live y → (g.label (.carryIn d) y ↔ g.atEnd d x)
  incr : ∀ x y, Across g.track (g.move d) a x y →
    (g.label (.digit d) y ↔ flip (g.label (.digit d) x) (g.label (.carryIn d) x))
  copy : ∀ x y, Across g.track (g.move (!d)) a x y →
    (g.label (.digit d) y ↔ g.label (.digit d) x)

structure Shape (a : Nat) extends g.Spine a where
  axis : ∀ d, g.Counter a d

theorem spine_iff : g.accepts a spine ↔ g.Spine a := by
  simp only [Site.accepts,spine,List.forall_mem_cons,nil_iff,and_true,now_iff,far_iff,
    F.only_iff,F.high,truth,true_implies]
  constructor
  · rintro ⟨p,q,r,s,t,u,v,w⟩
    exact ⟨p,q,r,s,t,u,fun x h l k => v x ⟨h,l,k⟩,w⟩
  · intro h
    exact ⟨h.more,h.finish,h.alive,h.stop,h.sink,h.back,fun x k =>
      h.anchor x k.1 k.2.1 k.2.2,h.origin⟩

theorem counter_iff (d) : g.accepts a (counter d) ↔ g.Counter a d := by
  simp only [counter,accepts_append,copies_iff,transmits_iff]
  simp only [Site.accepts,List.forall_mem_cons,nil_iff,and_true,now_iff,F.different_iff,
    F.high,truth,true_implies]
  constructor
  · rintro ⟨⟨⟨⟨p,q,r,s⟩,u⟩,v⟩,w⟩
    exact ⟨p,q,fun x k l => r x ⟨k,l⟩,s,u,v,w⟩
  · intro h
    exact ⟨⟨⟨⟨h.zero,h.first,fun x k => h.step x k.1 k.2,h.back⟩,h.carry⟩,h.incr⟩,h.copy⟩

theorem shape_iff : g.accepts a shape ↔ g.Shape a := by
  rw [shape,accepts_append,accepts_append,spine_iff,counter_iff,counter_iff]
  constructor
  · rintro ⟨⟨s,p⟩,q⟩
    exact ⟨s,fun | false => p | true => q⟩
  · exact fun h => ⟨⟨h.toSpine,h.axis false⟩,h.axis true⟩

end Site
end ModalDL.Grid
