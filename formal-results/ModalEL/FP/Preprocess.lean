import ModalEL.FP.Encode

/-! One stream emits the complete classification instance. The clock
expression e depends only on the input length. Each variable loop uses
register 0 for its own index and register 1 for the enclosing index. -/

namespace ModalEL.FP.Emit
open ModalDL ModalDL.Time ModalDL.Transducer Horn Simulation Log
variable (m : Device)

noncomputable def transitions :=
  let t := Term.index 0
  block (inventory m.View) fun v =>
    rule [stateId m t v.1, cellId m t (.const 1) (some v.2)]
      (stateId m (t + .const 1) (next m v))

noncomputable def moves :=
  let t := Term.index 1
  let i := Term.index 0
  block (inventory m.View) fun v => block (inventory (Window m)) fun a =>
    rule [stateId m t v.1, cellId m t (.const 1) (some v.2),
      cellId m t i a.1, cellId m t (i + .const 1) (some a.2.1),
      cellId m t (i + .const 2) (some a.2.2)]
      (cellId m (t + .const 1) (i + .const 1) (some (update m v a)))

noncomputable def results (e : Term) :=
  let i := Term.index 0
  block (inventory (Simulation.Row m)) fun a => block (showBit m a).toList fun b =>
    rule [cellId m e (i + .const 1) (some a)] (outId i b)

noncomputable def clauses (e : Term) :=
  rule [startId] (stateId m (.const 0) m.begin) ++
  Stream.loop (e + .const 1) (rule [startId] (cellId m (.index 0) (.const 0) none)) ++
  Stream.loop (span e + .const 1) (input m) ++
  Stream.loop e (transitions m) ++
  Stream.loop e (.loop (span e) (moves m)) ++
  Stream.loop (cap e) (results m e)

noncomputable def directory (e : Term) :=
  name startId ++
  Stream.loop (cap e) (name (outId (.index 0) false) ++ name (outId (.index 0) true)) ++
  Stream.loop (e + .const 1) (block (inventory m.Q) fun p =>
    name (stateId m (.index 0) p)) ++
  Stream.loop (e + .const 1) (.loop (span e + .const 2)
    (block (inventory (Option (Simulation.Row m))) fun a =>
      name (cellId m (.index 1) (.index 0) a)))

variable {e : Term} {x : Word} {q : Nat} (clock : ∀ r, e.eval x.length r = q)
include clock

theorem run_directory (y r) :
    (directory m e).run x y r = (task m x q).names.flatMap (fun i => item (.num i)) := by
  simp only [directory, run_loop, run_block, Stream.run_append, run_name, eval_out m,
    eval_cell, eval_state, eval_start, eval_here, eval_outer, eval_const,
    Term.eval_add, eval_cap, eval_span, clock, task, labels, states, outputs, cells,
    List.flatMap_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_assoc, List.append_nil, List.append_assoc, code_start]

theorem run_clauses (y r) :
    (clauses m e).run x y r = (task m x q).rules.flatMap (fun a => item (pack a)) := by
  simp only [clauses, moves, results, transitions, run_loop, run_block, Stream.run_append,
    run_rule, run_input, eval_out m, eval_cell, eval_state, eval_start, eval_here, eval_outer,
    eval_const, Term.eval_add, eval_cap, eval_span, clock, task, rules, Rule.map,
    beginRule, borderRule, stateRule, cellRule, outRule, List.map_cons, List.map_nil,
    List.flatMap_map, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_assoc, List.append_nil, List.append_assoc, code_start]

end ModalEL.FP.Emit
