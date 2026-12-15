import ModalEL.FP.Syntax
import ModalEL.FP.Preprocess

/-! Classification on the full OWL syntax. The expanded chain-range
condition is part of the promise. A profile may impose further validation
conditions as long as it includes the role-free conjunction fragment. -/

namespace ModalEL.FP.Full
open ModalDL.Time

def Document.expanded (x : Document) :=
  (Presence.pair x.axioms 0 0).normalize.expandedRangeOK

structure Profile where
  accepts : Document → Prop
  includes : ∀ t : Horn.Task, t.legal → accepts (ofHorn t)

def expanded : Profile := ⟨fun _ => True, fun _ _ => trivial⟩

def presentation (p : Profile) : Presentation where
  Input := Document
  doc := Code.doc
  batch := Document.batch
  legal x := x.ids.Nodup ∧ x.expanded ∧ p.accepts x

theorem code_inj (p : Profile) {x y : Document}
    (e : ((presentation p).code x).word = ((presentation p).code y).word) : x = y := by
  obtain ⟨a, b⟩ := D.pair.inj (D.word_inj e)
  exact Code.injective a ((ModalDL.Regex.Emit.seq_injective (f := D.num)
    (fun _ _ => iff_of_eq (D.num.injEq ..)) x.ids y.ids).mp b)

theorem legal (p : Profile) {t : Horn.Task} (h : t.legal) :
    (presentation p).legal (ofHorn t) :=
  ⟨h.1, (Horn.ranges t.rules 0 0).2, p.includes _ h⟩

open Emit Log Horn

variable (m : ModalDL.Transducer.Device)

noncomputable def pre (e : Term) :=
  let laws := clauses m e ++ Stream.fixed endList
  let sig := directory m e ++ Stream.fixed endList
  join (join (.fixed endList) (join (.fixed endList) laws)) sig

theorem preprocessing (p : Profile) {e : Term} {x : Word} {q : Nat}
    (clock : ∀ r, e.eval x.length r = q) :
    (pre m e).print x [] =
      ((presentation p).code (ofHorn (Simulation.task m x q))).word := by
  simp only [pre, Stream.print, run_join, Stream.run_append, run_clauses m clock,
    run_directory m clock, Presentation.code, presentation, Document.batch, ofHorn, Code.doc]
  rw [D.word, D.word, D.word, seq_word Code.ax, seq_word D.num (Simulation.task m x q).names]
  simp only [laws, List.flatMap_map]
  rfl

theorem input_size (p : Profile) {q : Nat → Nat} (hq : ModalDL.Polynomial q) :
    ∃ s, ModalDL.Polynomial s ∧ ∀ x : Word,
      ((presentation p).code (ofHorn (Simulation.task m x (q x.length)))).word.length ≤
        s x.length := by
  obtain ⟨e, clock⟩ := Log.polynomial hq
  obtain ⟨s, hs, size⟩ := (pre m e).output_polynomial
  refine ⟨s, hs, fun x => ?_⟩
  rw [← preprocessing m p (clock x.length)]
  exact size x []

end ModalEL.FP.Full
