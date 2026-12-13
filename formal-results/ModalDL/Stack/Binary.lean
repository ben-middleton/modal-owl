import ModalDL.Transducer.Classes

/-! In a lower bound the source machine may read an arbitrary binary
word. No prefix condition is imposed on its input. The tree convention
is internal to the reduction and applies to the output instance. -/
namespace ModalDL.Stack.Binary
open Time Decision Circuit Transducer
variable {l : Level} {L : Word → Prop} {P : Decision.{u}}

def within (l : Level) (L : Word → Prop) :=
  ∃ (m : Machine) (p : Nat → Nat), Polynomial p ∧
    (∀ w k, m.Accepts w k → L w) ∧
    ∀ w, L w → m.Accepts w (l.tower (p w.length))

def encoded (L : Word → Prop) : Decision := ⟨Word,D.seq switch,fun _ => True,L⟩

theorem reduces (h : within l L) : (encoded L).Reduces (hardInputs l) := by
  obtain ⟨m,p,hp,s,c⟩ := h
  obtain ⟨f,hf⟩ := clock hp
  let build := Prog.both (Lowering.listing f) .copy
  refine Reduces.trans (Q:=Grid.problem m.palette.tiles l) ⟨build,?_⟩ (Grid.reduction ..)
  intro w _
  change Word at w
  let x := D.seq switch w
  refine ⟨(p x.mass,w),trivial,Compiler.pair_congr (Lowering.list_range (hf x)) rfl,?_⟩
  let z := Grid.side (Grid.Code.width l (p x.mass))
  have k : 0<z := Grid.side_pos _
  change L w ↔ Nonempty (Grid.Tiling m.palette.tiles w z)
  rw [← Nat.sub_add_cancel k,m.tiling]
  exact ⟨fun u => (c w u).mono (Nat.le_trans (l.mono (hp.mono (D.seq_length switch w)))
    (enough l _)),s w _⟩

theorem transfer (h : within l L) (q : Transducer.complete l P) :
    (encoded L).Reduces P := by
  have g := (hard_complete l).1.pull (reduces h)
  obtain ⟨K,k,e⟩ := g.totalize
  have i : (encoded L).Reduces (language K) :=
    ⟨.copy,fun x h => ⟨_,trivial,rfl,(e x h).symm⟩⟩
  exact i.trans (many_one.mpr (q.2 _ ((within_iff ..).mpr k)))

/-- Starting configuration on unencoded bits. -/
noncomputable def start (m : Device) (w : Word) : m.Config := by
  classical
  exact (m.begin,fun i => if i=m.data then w.map m.symbol else [])

theorem raw (c : Controller) (w : Word) :
    start (device c) w = config c (some c.begin) (Engine.raw w) := by
  refine Prod.ext rfl ?_
  funext i
  change Option Bool at i
  cases i with
  | none => simp [start,device,Engine.raw,expand,config]
  | some b => cases b <;> simp [start,device,Engine.raw,expand,config]

def many (L : Word → Prop) (P : Decision) :=
  ∃ (m : Device) (p : Nat → Nat), Polynomial p ∧
    ∀ w, let z := m.run (start m w) (p w.length)
         m.halt z ∧ ∃ y, P.legal y ∧ m.output z=(P.code y).word ∧ (L w ↔ P.yes y)

theorem compile (h : (encoded L).Reduces P) : many L P := by
  obtain ⟨f,h⟩ := h
  have g : Fast id (fun w : Word => (f.run (D.seq switch w)).word) :=
    (program f).apply (Fast.refl id).serialize
  obtain ⟨c,p,hp,t⟩ := g
  let r := Circuit.initial.seq c
  refine ⟨device r,_,((Polynomial.mul (.const 4) .var).add (.const 6)).add hp,fun w => ?_⟩
  obtain ⟨y,e,b,u⟩ := h w trivial
  obtain ⟨n,l,k⟩ := t w
  have v := controller ((initial_run w).thenDo (k [] [] []))
  have a : (device r).halt ((device r).run (config r (some r.begin) (Engine.raw w))
      (4*w.length+6+n)) := by
    rw [show r=Circuit.initial.seq c from rfl,v]; rfl
  dsimp only [id] at l ⊢
  rw [raw,Device.pad _ a (Nat.add_le_add_left l _)]
  refine ⟨a,y,e,?_,u⟩
  rw [show r=Circuit.initial.seq c from rfl,v,display]
  exact congrArg D.word b

theorem hard (q : Transducer.complete l P) : ∀ L, within l L → many L P :=
  fun _ h => compile (transfer h q)

def member (l : Level) (P : Decision) :=
  ∃ (m : Machine) (p : Nat → Nat), Polynomial p ∧
    ∀ x, P.legal x →
      (∀ k, m.Accepts (P.code x).word k → P.yes x) ∧
      (P.yes x → m.Accepts (P.code x).word (l.tower (p (P.code x).word.length)))

theorem upper (q : Transducer.member l P) : member l P := by
  obtain ⟨L,⟨m,p,hp,s,c⟩,t⟩ := q
  refine ⟨m,p,hp,fun x h => ⟨fun k a => (t x h).mp (s _ k a),fun y => ?_⟩⟩
  exact (c _ ((t x h).mpr y)).mono (l.mono (hp.mono (mass_word _)))

theorem complete (q : Transducer.complete l P) :
    member l P ∧ ∀ L, within l L → many L P := ⟨upper q.1,hard q⟩

end ModalDL.Stack.Binary
