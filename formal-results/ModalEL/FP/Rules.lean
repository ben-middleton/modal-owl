import ModalEL.FP.Names

/-! A time slice is a monotone circuit layer, shared by all output bits.
Each entry of a fixed local truth table gives one conjunction inclusion.
No role, individual name or modal constructor is used. -/

namespace ModalEL.FP.Simulation
open ModalDL ModalDL.Transducer Horn
variable (m : Device)

def beginRule : Rule (Label m) := ⟨[.start], .state 0 m.begin⟩
def borderRule (t : Nat) : Rule (Label m) := ⟨[.start], .cell t 0 none⟩
noncomputable def loadRule (i : Nat) (b : Option Bool) : Rule (Label m) :=
  ⟨[.start], .cell 0 (i+1) (some (initial m b))⟩

def stateRule (t : Nat) (v : m.View) : Rule (Label m) :=
  ⟨[.state t v.1, .cell t 1 (some v.2)], .state (t+1) (next m v)⟩

def cellRule (t i : Nat) (v : m.View) (a : Window m) : Rule (Label m) :=
  ⟨[.state t v.1, .cell t 1 (some v.2), .cell t i a.1,
    .cell t (i+1) (some a.2.1), .cell t (i+2) (some a.2.2)],
    .cell (t+1) (i+1) (some (update m v a))⟩

def outRule (q i : Nat) (a : Row m) (b : Bool) : Rule (Label m) :=
  ⟨[.cell q (i+1) (some a)], .out i b⟩

variable (w : Word) (q : Nat)

noncomputable def rules :=
  [beginRule m] ++
  ((List.range (q+1)).map (borderRule m) ++
  ((List.range (width w.length q + 1)).map (fun i => loadRule m i w[i]?) ++
  ((List.range q).flatMap (fun t => (inventory m.View).map (stateRule m t)) ++
  ((List.range q).flatMap (fun t => (List.range (width w.length q)).flatMap fun i =>
      (inventory m.View).flatMap fun v => (inventory (Window m)).map (cellRule m t i v)) ++
  (List.range (capacity w.length q)).flatMap (fun i => (inventory (Row m)).flatMap fun a =>
      (showBit m a).toList.map (outRule m q i a))))))

noncomputable def task : Task :=
  ⟨(rules m w q).map (Rule.map (code m)), (labels m w.length q).map (code m)⟩

private theorem checkRules (P : Rule (Label m) → Prop) :
    (∀ r ∈ rules m w q, P r) ↔
    P (beginRule m) ∧
    (∀ t ≤ q, P (borderRule m t)) ∧
    (∀ i ≤ width w.length q, P (loadRule m i w[i]?)) ∧
    (∀ t < q, ∀ v, P (stateRule m t v)) ∧
    (∀ t < q, ∀ i < width w.length q, ∀ v a, P (cellRule m t i v a)) ∧
    (∀ i < capacity w.length q, ∀ a b, showBit m a = some b → P (outRule m q i a b)) := by
  simp only [rules, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    List.forall_mem_cons, List.mem_range, List.not_mem_nil, in_inventory,
    Option.mem_toList, Option.mem_def, Nat.lt_succ_iff, implies_true, and_true,
    true_implies, false_implies]

theorem legal : (task m w q).legal := by
  refine ⟨unique m _ _, ?_⟩
  suffices ∀ r ∈ rules m w q, r.head ∈ labels m w.length q ∧
      ∀ a ∈ r.body, a ∈ labels m w.length q by
    intro r hr
    obtain ⟨r, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨head, body⟩ := this r hr₀
    refine ⟨List.mem_map_of_mem head, ?_⟩
    intro a ha
    obtain ⟨a, ha₀, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map_of_mem (body a ha₀)
  rw [checkRules]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [beginRule, borderRule, loadRule, stateRule, cellRule, outRule,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, declared, width] <;> intros <;> (repeat' apply And.intro) <;>
    first | trivial | omega

/-- Interpret each machine fact by its value in the actual computation.
This interpretation separates the source from every false output fact. -/
noncomputable def trueAt : Label m → Prop
  | .start => True
  | .state t p => p = (atTime m w t).1
  | .cell t i a => a = column m (atTime m w t) i
  | .out i b => showBit m (row m (atTime m w q) i) = some b

theorem sound : Horn.Closed (rules m w q) (trueAt m w q) := by
  unfold Horn.Closed
  rw [checkRules]
  simp only [beginRule, borderRule, loadRule, stateRule, cellRule, outRule,
    List.forall_mem_cons, List.not_mem_nil, implies_true, trueAt, column,
    false_implies, true_implies, and_true, Option.some.injEq]
  refine ⟨rfl, trivial, fun i _ => (load m w i).symm, ?_, ?_, ?_⟩
  · rintro t _ ⟨p, a⟩ ⟨rfl, rfl⟩
    exact next_ok m (atTime m w t)
  · rintro t _ i _ ⟨p, a⟩ ⟨left, now, right⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact update_ok m (atTime m w t) i
  · rintro i _ a b hb rfl
    exact hb

/-- Derive the trace needed for the answer. At time t the available
prefix loses at most t positions to reads from the right neighbour. -/
theorem propagate {P} (h : Horn.Closed (rules m w q) P) (s : P .start)
    (t : Nat) (ht : t ≤ q) :
    P (.state t (atTime m w t).1) ∧
      ∀ i, i+t ≤ width w.length q + 1 → P (.cell t i (column m (atTime m w t) i)) := by
  unfold Horn.Closed at h
  rw [checkRules] at h
  obtain ⟨first, border, input, step, move, _⟩ := h
  simp only [beginRule, borderRule, loadRule, stateRule, cellRule, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at first border input step move
  have room : q ≤ width w.length q := Nat.le_add_left ..
  induction t with
  | zero =>
    refine ⟨first s, ?_⟩
    rintro (_ | i) hi
    · exact border 0 ht s
    · rw [column, load]
      exact input i (by omega) s
  | succ t ih =>
    obtain ⟨st, cs⟩ := ih (by omega)
    let z := atTime m w t
    have top : P (.cell t 1 (some (row m z 0))) := cs 1 (by omega)
    constructor
    · have nextState := step t ht (view m z) ⟨st, top⟩
      rw [next_ok] at nextState
      exact nextState
    · rintro (_ | i) hi
      · exact border _ ht s
      · have nextCell := move t ht i (by omega) (view m z) (window m z i)
          ⟨st, top, cs i (by omega), cs (i+1) (by omega), cs (i+2) (by omega)⟩
        rw [update_ok] at nextCell
        exact nextCell

theorem entry (i : Nat) (hi : i < capacity w.length q) (b : Bool) :
    (task m w q).batch.entails (code m .start) (code m (.out i b)) ↔
      showBit m (row m (atTime m w q) i) = some b := by
  rw [task_iff, task, rename (code_inj m)]
  constructor
  · exact fun h => h _ (sound m w q) trivial
  · intro e P closed start
    have trace := (propagate m w q closed start q (Nat.le_refl _)).2
    unfold Horn.Closed at closed
    rw [checkRules] at closed
    obtain ⟨_, _, _, _, _, finish⟩ := closed
    apply finish i hi _ b e
    simp only [outRule, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact trace (i+1) (by unfold width; omega)

end ModalEL.FP.Simulation
