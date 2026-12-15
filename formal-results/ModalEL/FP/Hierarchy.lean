import ModalEL.PresenceHierarchy
import ModalEL.FP.Space
import ModalDL.Stack.Binary

/-! Classification returns the complete matrix of necessary inclusions.
Use the same word encoding and deterministic polynomial-time devices as
the Modal DL development, with a stricter reduction for FP. -/

namespace ModalEL.FP
open ModalDL ModalDL.Time ModalDL.Transducer

/-- Functions of arbitrary bit strings, measured in the original input
length. Halting early leaves the returned word unchanged. -/
def InFP (f : Word → Word) :=
  ∃ (m : Device) (p : Nat → Nat), Polynomial p ∧
    ∀ w, let z := m.run (Stack.Binary.start m w) (p w.length)
         m.halt z ∧ m.output z = f w

/-- Inputs are typed and promised well formed. A machine need only give the
specified answer on those inputs. -/
def Member (P : FunctionProblem) :=
  ∃ (m : Device) (p : Nat → Nat), Polynomial p ∧
    ∀ u, P.legal u →
      let x := P.code u
      let z := m.run (m.initial x) (p x.word.length)
      m.halt z ∧ m.output z = (P.output u).word

def Small (p : Log.Stream) :=
  ∃ c : Nat, ∀ x : Word, p.space x.length [] ≤ c * (x.length.log2 + 1)

theorem small (p : Log.Stream) : Small p := ⟨p.factor, p.logspace⟩

/-- One call, with read-only access to the original input at both stages.
Both bounds are measured in bits of the original input. -/
def Reduces (f : Word → Word) (P : FunctionProblem) :=
  ∃ pre post : Log.Stream, Small pre ∧ Small post ∧ ∀ x, ∃ u, P.legal u ∧
    pre.print x [] = (P.code u).word ∧ post.print x (P.output u).word = f x

def Hard (P : FunctionProblem) := ∀ f, InFP f → Reduces f P
def Complete (P : FunctionProblem) := Member P ∧ Hard P

theorem member_of_program {P : FunctionProblem} (a : Prog)
    (ha : ∀ u, P.legal u → a.run (P.code u) = P.output u) : Member P := by
  obtain ⟨m, p, hp, run⟩ := implement (f := a.run) ⟨a, fun _ => rfl⟩
  refine ⟨m, p, hp, fun u hu => ?_⟩
  have e := run (P.code u)
  dsimp only at e ⊢
  rw [m.pad e.1 (hp.mono (Circuit.mass_word _)), ← ha u hu]
  exact e

/-- A clock in word length can be simulated using a polynomial in the
tree mass, by allowing four bits per unit of mass. Halting freezes the
configuration. The simulated answer is needed only on legal requests. -/
theorem program_of_member {P : FunctionProblem} (h : Member P) :
    ∃ a : Prog, ∀ u, P.legal u → a.run (P.code u) = P.output u := by
  obtain ⟨m, p, hp, run⟩ := h
  obtain ⟨a, ha⟩ := m.interpreter _ (hp.comp ((Polynomial.const 4).mul .var))
  refine ⟨.after m.write a, fun u hu => ?_⟩
  obtain ⟨halt, out⟩ := run u hu
  rw [Prog.run_after, ha, id_eq, m.pad halt (hp.mono (D.word_size _))]
  exact m.write_eval _ _ out

/-- The ontology and the ordered signature of its classification task. -/
structure Batch where
  v : Vocabulary
  d : DataMap (v.sig 0)
  laws : List (OWLAxiom v)
  ids : List Nat

namespace Batch

def entails (b : Batch) (i j : Nat) :=
  Presence.Entails (Presence.pair b.laws i j) .necessary
    (Presence.withSlots b.d (Presence.source b.laws i j).table.length)

noncomputable def matrix (b : Batch) :=
  D.seq (fun t => bit (b.entails t.1 t.2)) (cross b.ids b.ids Prod.mk)

theorem hierarchy_entry (b : Batch) (rigid : b.v.flexible = 0) (oracle : Presence.Oracle b.v)
    (ok : ∀ i ∈ b.ids, ∀ j ∈ b.ids, Presence.valid b.laws b.d oracle i j)
    {i j} (hi : i ∈ b.ids) (hj : j ∈ b.ids) :
    (i, j) ∈ Presence.hierarchy b.laws b.ids oracle ↔ b.entails i j := by
  rw [Presence.hierarchy_correct b.laws rigid b.ids b.d ok]
  simp [hi, hj, entails]

end Batch

/-- A presentation includes the encoded ontology, with the signature
supplied separately. Subsumption is asked only for the requested names. -/
structure Presentation where
  Input : Type u
  doc : Input → D
  batch : Input → Batch
  legal : Input → Prop

namespace Presentation

def code (P : Presentation) (u : P.Input) :=
  D.pair (P.doc u) (D.seq D.num (P.batch u).ids)

noncomputable def problem (P : Presentation) : FunctionProblem where
  Input := P.Input
  legal := P.legal
  code := P.code
  output u := (P.batch u).matrix

/-- A single atomic subsumption question, returning one encoded bit. -/
noncomputable def pairs (P : Presentation) : FunctionProblem where
  Input := P.Input × Nat × Nat
  legal z := P.legal z.1 ∧ z.2.1 ∈ (P.batch z.1).ids ∧ z.2.2 ∈ (P.batch z.1).ids
  code z := .pair (P.code z.1) (.pair (.num z.2.1) (.num z.2.2))
  output z := bit ((P.batch z.1).entails z.2.1 z.2.2)

def PairProgram (P : Presentation) (a : Prog) :=
  ∀ u, P.legal u → ∀ i ∈ (P.batch u).ids, ∀ j ∈ (P.batch u).ids,
    a.run (.pair (P.code u) (.pair (.num i) (.num j))) = bit ((P.batch u).entails i j)

open Prog in
def classify (a : Prog) :=
  bind copy.right (map copy.right.outer
    (after a (both copy.outer.outer (both current.outer current))))

theorem classify_eval {P : Presentation} {a : Prog} (h : P.PairProgram a)
    (u) (hu : P.legal u) : (classify a).run (P.code u) = (P.batch u).matrix := by
  unfold Batch.matrix cross
  refine Prog.bind_to (a := D.num) rfl ?_
  intro i hi
  refine Prog.map_to (a := D.num) rfl ?_
  exact fun j hj => h u hu i hi j hj

/-- For the full profile this uses the polynomial single-pair procedure
of Theorem 2. For the hard fragment we construct that procedure in Lean. -/
theorem upper {P : Presentation} {a : Prog} (h : P.PairProgram a) :
    Member P.problem :=
  member_of_program (classify a) (classify_eval h)

theorem upper_from_pairs {P : Presentation} (h : Member P.pairs) : Member P.problem := by
  obtain ⟨a, ha⟩ := program_of_member h
  exact upper (a := a) (fun u hu i hi j hj => ha (u,i,j) ⟨hu,hi,hj⟩)

private def address (t : Nat × Nat) := D.pair (.num t.1) (.num t.2)
private theorem address_inj (x y) : address x = address y ↔ x = y := by
  cases x; cases y; simp [address]

open Prog

private def positions :=
  bind copy.right (map copy.right.outer (both current.outer current))

private theorem positions_eval (P : Presentation) (u : P.Input) :
    positions.run (P.code u) = D.seq address (cross (P.batch u).ids (P.batch u).ids Prod.mk) := by
  unfold cross
  refine bind_to (a := D.num) rfl (fun _ _ => ?_)
  exact map_to (a := D.num) rfl (fun _ _ => rfl)

/-- A classification procedure also decides any specified entry.
On both sides the input contains the same ordered signature. -/
def lookup (a : Prog) :=
  bin .get (bin .index copy.right (after positions copy.left)) (after a copy.left)

private theorem atIndex {A : Type} [DecidableEq A] (g : A → D)
    (inj : ∀ x y, g x = g y ↔ x=y) (f : A → D) {xs : List A} {t : A} (h : t ∈ xs) :
    Op.get.run (.pair (.num ((xs.map g).idxOf (g t))) (.seq f xs)) = f t := by
  rw [Compiler.idx_map g inj]
  have e := seq_get f xs ⟨_, List.idxOf_lt_length h⟩
  rw [DL.at_idx h] at e
  exact e

theorem pair_of_upper {P : Presentation} (h : Member P.problem) : Member P.pairs := by
  obtain ⟨a, ha⟩ := program_of_member h
  apply member_of_program (lookup a)
  rintro ⟨u,i,j⟩ ⟨hu, hi, hj⟩
  have mem : (i,j) ∈ cross (P.batch u).ids (P.batch u).ids Prod.mk :=
    mem_cross.mpr ⟨i, hi, j, hj, rfl⟩
  have e : a.run (P.code u) = (P.batch u).matrix := ha u hu
  change (lookup a).run (.pair (P.code u) (address (i,j))) = bit ((P.batch u).entails i j)
  rw [lookup, run_bin, run_bin, run_after, run_after, run_right, run_left, run_copy,
    D.fst, D.snd, positions_eval, e, Op.run, D.fst, D.snd, D.list_seq, Batch.matrix]
  exact atIndex address address_inj (fun t => bit ((P.batch u).entails t.1 t.2)) mem

end Presentation
end ModalEL.FP
