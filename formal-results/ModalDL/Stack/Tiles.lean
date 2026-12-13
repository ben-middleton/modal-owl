import ModalDL.Stack.Palette

/-! Horizontal agreement carries a single finite-control choice and a
sliding window of stack symbols across the row. Vertical agreement
updates the middle column. The left edge verifies the choice against
all top symbols. -/
namespace ModalDL.Stack.Machine
variable (m : Machine)

structure Ticket where
  state : m.Q
  action : m.Acts
  result : m.Q

structure Tile where
  tick : m.Ticket
  prev : Option m.Row
  now : m.Row
  after : m.Row

instance finiteTicket : Finite m.Ticket :=
  Finite.via (fun v : m.Q × m.Acts × m.Q => ⟨v.1,v.2.1,v.2.2⟩) fun x =>
    ⟨(x.state,x.action,x.result),rfl⟩

instance finiteTile : Finite m.Tile :=
  Finite.via (fun v : m.Ticket × Option m.Row × m.Row × m.Row =>
    ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩) fun x => ⟨(x.tick,x.prev,x.now,x.after),rfl⟩

instance inhabitedTile : Nonempty m.Tile :=
  ⟨⟨⟨m.begin,m.idle,m.begin⟩,none,fun _ => none,fun _ => none⟩⟩

def output (x : m.Tile) : m.Row := fun i =>
  match x.tick.action i with
  | .keep => x.now i
  | .pop => x.after i
  | .push b => match x.prev with | none => some b | some u => u i

noncomputable def first (v : Option Bool) : m.Row := by
  classical
  exact fun i => if i=m.input then v.map m.symbol else none

noncomputable def palette : Palette m.Tile where
  walk x y := x.tick=y.tick ∧ some x.now=y.prev ∧ x.after=y.now
  step x y := x.tick.result=y.tick.state ∧ m.output x=y.now
  load v x := x.tick.state=m.begin ∧ x.now=m.first v
  west x := x.prev=none ∧ m.valid x.tick.state x.now x.tick.action x.tick.result
  endRow x := m.accept x.tick.state

def prior (s : m.Store) : Nat → Option m.Row
  | 0 => none
  | i+1 => some (m.read s i)

def window (s : m.Store) (t : m.Ticket) (i : Nat) : m.Tile :=
  ⟨t,m.prior s i,m.read s i,m.read s (i+1)⟩

theorem loaded (w i) : m.read (m.load w) i = m.first w[i]? := by
  funext k
  by_cases e : k=m.input <;> simp [first,read,load,e]

theorem update_cell (s : m.Store) (t) (i) :
    m.output (m.window s t i) = m.read (m.update s t.action) i := by
  funext k
  simp only [window,output,update,read]
  cases e : t.action k with
  | keep => rfl
  | pop => simp [Edit.run,List.getElem?_tail]
  | push b => cases i <;> rfl

theorem make {w n} (h : m.Accepts w n) :
    ∃ u, m.palette.Fits w (n+1) u := by
  obtain ⟨q,a,b,f,l⟩ := h.plan
  let t (j : Nat) : m.Ticket :=
    if j<n then ⟨q j,a j,q (j+1)⟩ else ⟨q j,m.idle,q j⟩
  have hq (j) : (t j).state=q j := by dsimp [t]; split <;> rfl
  let u (i j) := m.window (m.history w a j) (t j) i
  refine ⟨u,?_⟩
  constructor
  · exact fun _ _ _ _ => ⟨rfl,rfl,rfl⟩
  · intro i j _ e
    have hj : j<n := by omega
    have k : t j=⟨q j,a j,q (j+1)⟩ := if_pos hj
    exact ⟨by change (t j).result=(t (j+1)).state; rw [hq,k],
      by change m.output (m.window _ (t j) i)=m.read (m.history w a (j+1)) i
         rw [update_cell,k,history]⟩
  · exact fun i _ => ⟨(hq 0).trans b,m.loaded w i⟩
  · intro j e
    refine ⟨rfl,?_⟩
    change m.valid (t j).state _ (t j).action (t j).result
    unfold u window
    dsimp [t]
    split
    · exact l j (by assumption)
    exact m.wait _ _
  · intro i _
    change m.accept (t n).state
    rw [hq]; exact f

end ModalDL.Stack.Machine
