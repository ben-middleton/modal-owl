import ModalEL.FP.Horn
import ModalDL.Automaton.Filter
import ModalDL.Transducer.Scan

/-! A polynomial-time classifier for the fragment used in the reduction.
On each pass replace the list by the source and the heads of all enabled
rules, in their original order. It can grow by at most one entry per rule
over the entire iteration, even if several rules have the same head. -/

namespace ModalEL.FP.Horn
open ModalDL.Time ModalDL.Regex.Emit

def ready (s : List Nat) (r : Rule Nat) := r.body.all (fun a => s.contains a)
def pass (rs : List (Rule Nat)) (i : Nat) (s : List Nat) :=
  i :: (rs.filter (ready s)).map Rule.head

variable (rs : List (Rule Nat)) (i : Nat)

def stage : Nat → List Nat
  | 0 => [i]
  | k+1 => pass rs i (stage k)

private theorem enabled {s r} :
    ready s r = true ↔ ∀ a ∈ r.body, a ∈ s := by simp [ready]

private theorem include_rules {s u : List Nat} (h : s ⊆ u) :
    (rs.filter (ready s)).Sublist (rs.filter (ready u)) := by
  induction rs with
  | nil => exact .slnil
  | cons r rs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases e : ready s r = true
    · have k := (enabled (s := u) (r := r)).mpr (fun a ha => h (enabled.mp e a ha))
      rw [if_pos e, if_pos k]
      exact ih.cons₂ r
    · rw [if_neg e]
      split
      · exact ih.cons r
      · exact ih

private theorem grows (k) : (stage rs i k).Sublist (stage rs i (k+1)) := by
  induction k with
  | zero => exact (List.nil_sublist _).cons₂ i
  | succ k ih => exact ((include_rules rs ih.subset).map Rule.head).cons₂ i

private theorem strict (k) (h : stage rs i k ≠ stage rs i (k+1)) :
    k+1 < (stage rs i (k+1)).length := by
  have l := grows rs i k
  have lt := Nat.lt_of_le_of_ne l.length_le (fun e => h (l.eq_of_length e))
  induction k with
  | zero => exact lt
  | succ k ih =>
    have ne : stage rs i k ≠ stage rs i (k+1) :=
      fun e => h (congrArg (pass rs i) e)
    have a := grows rs i k
    have := ih ne a (Nat.lt_of_le_of_ne a.length_le (fun e => ne (a.eq_of_length e)))
    omega

theorem stable : stage rs i rs.length = stage rs i (rs.length+1) := by
  by_cases e : stage rs i rs.length = stage rs i (rs.length+1)
  · exact e
  have h := strict rs i _ e
  simp only [stage, pass, List.length_cons, List.length_map] at h
  have := List.length_filter_le (ready (stage rs i rs.length)) rs
  omega

theorem decides (j) : j ∈ stage rs i rs.length ↔ Follows rs i j := by
  constructor
  · intro mem P closed start
    suffices ∀ k, ∀ a ∈ stage rs i k, P a from this _ j mem
    intro k
    induction k with
    | zero => simpa [stage] using start
    | succ k ih =>
      simp only [stage, pass, List.forall_mem_cons, List.forall_mem_map]
      refine ⟨start, fun r hr => ?_⟩
      obtain ⟨hr, ok⟩ := List.mem_filter.mp hr
      exact closed r hr (fun a ha => ih a (enabled.mp ok a ha))
  · intro h
    apply h (fun a => a ∈ stage rs i rs.length)
    · intro r hr ok
      rw [stable rs i, stage, pass]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hr, enabled.mpr ok⟩))
    · rw [stable rs i, stage, pass]
      exact List.mem_cons_self

open Prog Compiler

private def checkBody (body s : Prog) :=
  eqB (select body (contains s.outer current)) body

private theorem check_eval {x} {body s : Prog} {r : Rule Nat} {l : List Nat}
    (a : body.run x = D.seq D.num r.body) (b : s.run x = D.seq D.num l) :
    (checkBody body s).run x = switch (ready l r) := by
  have sel := select_eval (p := fun k => l.contains k)
    (c := contains s.outer current) a (fun k _ =>
      contains_eval (f := D.num) (fun _ _ => iff_of_eq (D.num.injEq ..)) (by rw [run_outer, b]) rfl)
  have e : r.body.filter (fun k => l.contains k) = r.body ↔ ready l r := by
    rw [List.filter_eq_self, ready, List.all_eq_true]
  unfold checkBody
  rw [eq_eval (seq_injective (f := D.num) (fun _ _ => iff_of_eq (D.num.injEq ..))) sel a]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, e]

private def enc (s : List Nat) :=
  D.pair (.pair (.seq encode rs) (.num i)) (.seq D.num s)

private def step :=
  let data := copy.right.left
  let heads := map (select data.left (checkBody current.left copy.right.right.outer)) current.right
  both data (both data.right heads)

private theorem step_eval (s : List Nat) (r) :
    step.run (.pair (encode r) (enc rs i s)) = enc rs i (pass rs i s) := by
  apply pair_congr rfl
  apply pair_congr rfl
  exact map_to (select_eval (p := ready s) rfl (fun _ _ => check_eval rfl rfl))
    (fun _ _ => rfl)

private theorem mass (k) :
    (D.seq D.num (stage rs i k)).mass ≤ 1 + (D.num i).mass + (D.seq encode rs).mass := by
  cases k with
  | zero =>
    have := (D.seq encode rs).pos
    simp only [stage, D.seq, D.mass, Nat.log2_zero]
    omega
  | succ k =>
    suffices ∀ xs : List (Rule Nat),
        (D.seq D.num ((xs.filter (ready (stage rs i k))).map Rule.head)).mass ≤
          (D.seq encode xs).mass by
      rw [stage, pass, D.seq, D.mass]
      exact Nat.add_le_add_left (this rs) _
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, D.seq, encode, D.mass] <;> omega

private theorem folded (xs : List (Rule Nat)) (k) :
    xs.foldl (fun s _ => pass rs i s) (stage rs i k) = stage rs i (k + xs.length) := by
  induction xs generalizing k with
  | nil => rfl
  | cons r xs ih =>
    rw [List.foldl_cons, ← stage, ih, List.length_cons]
    congr 1; omega

private def compute :=
  let init := both (both copy.left copy.right.left) (array [copy.right.left])
  Prog.scan copy.left init (ModalDL.Transducer.pad copy) step

private theorem compute_eval (j) :
    compute.run (.pair (.seq encode rs) (.pair (.num i) (.num j))) =
      enc rs i (stage rs i rs.length) := by
  have h := folded rs i rs 0
  rw [Nat.zero_add] at h
  rw [← h]
  refine scan_eval (enc := enc rs i) (a := stage rs i 0) rfl rfl (step_eval rs i) ?_
  intro ys zs e
  rw [folded]
  have cost := mass rs i (0 + ys.length)
  have size := D.seq_append encode ys zs
  rw [← e] at size
  simp only [ModalDL.Transducer.pad, ModalDL.Transducer.double, run_both, run_copy,
    enc, D.mass] at cost ⊢
  omega

def solve := contains compute.right copy.right.right

theorem solve_eval (t : Task) (a b : Nat) :
    solve.run (.pair (.seq encode t.rules) (.pair (.num a) (.num b))) =
      bit (t.batch.entails a b) := by
  have e := compute_eval t.rules a b
  have h := contains_eval (x := D.pair (.seq encode t.rules) (.pair (.num a) (.num b)))
    (f := D.num) (p := compute.right) (q := copy.right.right)
    (l := stage t.rules a t.rules.length) (a := b) (fun _ _ => iff_of_eq (D.num.injEq ..))
    (by rw [run_right, e]; rfl) rfl
  rw [task_iff, ← decides]
  apply h.trans
  by_cases ok : b ∈ stage t.rules a t.rules.length <;> simp [bit, ok, switch]

end ModalEL.FP.Horn
