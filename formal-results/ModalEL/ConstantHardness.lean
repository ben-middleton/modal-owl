import ModalEL.TableauProgram
import ModalDL.Stack.Binary

/-! NP-hardness for the two constant-domain fragments. The machine model
and the compilation of polynomial-time reductions on arbitrary bit strings
are shared with the Modal DL development. -/

namespace ModalEL.ConstantDomain
open ModalDL ModalDL.Time ModalDL.Stack

/-- A nondeterministic finite-stack machine recognizes L. There are no
accepting runs on negative inputs. Every positive input has an accepting
run within the polynomial bound, with idle steps allowed. -/
def NP (L : List Bool → Prop) :=
  ∃ (M : Machine) (q : Nat → Nat), Polynomial q ∧
    (∀ w k, M.Accepts w k → L w) ∧
    ∀ w, L w → M.Accepts w (q w.length)

def satisfiability : Decision where
  Input := Σ n m, CNF n m
  code x := Code.cnf x.2.2
  legal _ := True
  yes x := Sat x.2.2

/-- The promise fixes the two atomic classes, restricts the syntax and
requires both range checks. Even the queried subclass must be realizable. -/
def problem (p : Fragment) : Decision where
  Input := OWLSource p.vocab
  code := Code.source
  legal o :=
    o.lhs = .atom 2 ∧ o.rhs = .atom 0 ∧
    (∃ limit, (∀ k ∈ o.axioms, inclusion p limit k) ∧
      allowed p limit o.lhs ∧ allowed p limit o.rhs) ∧
    (o.normalize.rangeOK ∧ o.normalize.expandedRangeOK) ∧
    ∃ g : Frame _ (data p), ∃ w, Constant g w ∧ Presence.Models o.axioms g w ∧
      ∃ x, Presence.eval g o.lhs w x
  yes o := ConstantEntails o (data p)

theorem problem_inj (p : Fragment) {x y : (problem p).Input}
    (hx : (problem p).legal x) (e : ((problem p).code x).word = ((problem p).code y).word) :
    x = y := by
  obtain ⟨_, _, ⟨_, axs, l, r⟩, _⟩ := hx
  exact Code.source_unique axs l r e

/-- The clock uses the mass of the explicit list of bits. It is at least
the input length, so a positive computation can wait to fill the square. -/
theorem cnf_reduction {L} (h : NP L) : (Binary.encoded L).Reduces satisfiability := by
  obtain ⟨M, q, poly, sound, complete⟩ := h
  obtain ⟨clockProgram, length⟩ := clock poly
  let setup := Prog.both (Lowering.listing clockProgram) .copy
  refine ⟨.after (Tableau.Print.program M.palette) setup, ?_⟩
  intro w _
  change List Bool at w
  let x := D.seq switch w
  let t := q x.mass
  have prep : setup.run x = Tableau.Print.input t w := by
    unfold setup
    rw [Prog.run_both, Lowering.list_range (length x)]
    rfl
  refine ⟨⟨_, _, Tableau.pack (Tableau.clauses M.palette w t)⟩, trivial, ?_, ?_⟩
  · exact (congrArg (Tableau.Print.program M.palette).run prep).trans
      (Tableau.Print.program_eval t w M.palette)
  · exact Iff.trans (b := M.Accepts w t)
      ⟨fun yes => (complete w yes).mono (poly.mono (D.seq_length switch w)), sound w t⟩
      (Tableau.computation w t M).symm

theorem owl_reduction (p : Fragment) : satisfiability.Reduces (problem p) := by
  refine ⟨Emit.program p, ?_⟩
  rintro ⟨n, m, φ⟩ _
  obtain ⟨l, r, syntaxOK⟩ := allowed_syntax p φ
  refine ⟨encode p φ, ⟨l, r, ⟨_, syntaxOK, ?_, ?_⟩, range_checks p φ, consistent p φ _⟩,
    Emit.program_eval p φ, (constant_iff_sat p φ _).symm⟩
  · rw [l, allowed]; omega
  · rw [r, allowed]; omega

/-- A deterministic polynomial-time many-one reduction on raw binary
inputs for every language in NP, with no SAT hardness premise. -/
theorem np_hard (p : Fragment) (L : List Bool → Prop) (h : NP L) :
    Binary.many L (problem p) :=
  Binary.compile ((cnf_reduction h).trans (owl_reduction p))

end ModalEL.ConstantDomain
