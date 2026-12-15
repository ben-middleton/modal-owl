import ModalEL.ConstantBounds
import ModalDL.Time.Combinators
import ModalDL.Transducer.Device

/-! Appendix A. Compile each reduction to a fixed program on finite trees.
The project's transducer theorem implements these programs on binary words
in polynomial time. The programs see only the lists of variables and clauses.
In particular they have no access to an assignment or satisfiability test. -/

namespace ModalEL.ConstantDomain
open ModalDL.Time
variable {v : Vocabulary} {n m : Nat}

namespace Code

def index (i : Fin n) : D := .num i.val
def literal (l : Lit n) : D := .pair (index l.1) (.num l.2.toNat)
def row (φ : CNF n m) (j : Fin m) : D := .pair (index j) (.seq literal (φ.get j))

/-- Consecutive variable indices and numbered clauses, each a list of signed
indices. All indices are binary. The two lists also charge for unused variables
and empty clauses. -/
def cnf (φ : CNF n m) : D :=
  .pair (.seq index (List.finRange n)) (.seq (row φ) (List.finRange m))

def name : Individual v → D
  | .inl i => .tag 0 (index i)
  | .inr i => .tag 1 (index i)

def role : Role → D
  | .top => .num 0
  | .bot => .num 1
  | .named i => .tag 2 (.num i)

/-- Each constructor in either fragment has its own tag. The value 7 is
reserved for syntax excluded by `allowed_syntax`. -/
def term : Expr v → D
  | .top => .num 0
  | .atom i => .tag 1 (.num i)
  | .nom a => .tag 2 (name a)
  | .conj c e => .node (.num 3) (term c) (term e)
  | .diamond c => .tag 4 (term c)
  | .someR s c => .node (.num 5) (role s) (term c)
  | _ => .num 7

def ax : OWLAxiom v → D
  | .core (.sub c e) => .pair (term c) (term e)
  | _ => .num 7

def source (o : OWLSource v) : D :=
  .pair (.seq ax o.axioms) (.pair (term o.lhs) (term o.rhs))

private theorem seq_eq {A : Type} {f : A → D} {xs ys : List A}
    (unique : ∀ x ∈ xs, ∀ y, f x = f y → x = y)
    (h : D.seq f xs = D.seq f ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [D.seq] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head, tail⟩ := D.pair.inj h
      have e := unique x (List.mem_cons_self ..) y head
      rw [e, ih (fun z hz => unique z (List.mem_cons_of_mem _ hz)) tail]

/-- The input word determines the dimensions as well as every signed occurrence. -/
theorem cnf_inj {n' m' : Nat} {φ : CNF n m} {ψ : CNF n' m'}
    (h : (cnf φ).word = (cnf ψ).word) :
    (⟨n, m, φ⟩ : Σ n m, CNF n m) = ⟨n', m', ψ⟩ := by
  obtain ⟨vars, rows⟩ := D.pair.inj (D.word_inj h)
  have hn := congrArg (fun x => x.list.length) vars
  have hm := congrArg (fun x => x.list.length) rows
  simp only [D.list_seq, List.length_map, List.length_finRange] at hn hm
  subst n' m'
  suffices φ = ψ by rw [this]
  have e := congrArg D.list rows
  simp only [D.list_seq, List.map_inj_left] at e
  apply Vector.ext
  intro j hj
  have same := (D.pair.inj (e ⟨j, hj⟩ (mem_indices _))).2
  apply seq_eq _ same
  rintro ⟨i, b⟩ _ ⟨k, c⟩ eq
  cases b <;> cases c <;> simp [literal, index, Fin.val_inj] at eq ⊢ <;> assumption

private theorem name_inj {x y : Individual v} : name x = name y ↔ x = y := by
  cases x <;> cases y <;> simp [name, index, D.tag, Fin.val_inj]

private theorem role_inj {s t : Role} : role s = role t ↔ s = t := by
  cases s <;> cases t <;> simp [role, D.tag]

variable {p : Fragment} {limit : Nat}

private theorem term_inj {c e : Expr p.vocab} (hc : allowed p limit c)
    (h : term c = term e) : c = e := by
  induction c generalizing e <;> simp only [allowed] at hc <;> try contradiction
  all_goals cases e <;> simp [term, D.node, D.tag, name_inj, role_inj] at h ⊢
  all_goals try assumption
  case conj.conj _ _ left right _ _ => exact ⟨left hc.1 h.1, right hc.2 h.2⟩
  case someR.someR _ _ ih _ _ => exact ⟨h.1, ih hc.2 h.2⟩
  case diamond.diamond _ ih _ => exact ih hc h

private theorem ax_inj {s : OWLAxiom p.vocab} (hs : inclusion p limit s)
    (t : OWLAxiom p.vocab) (h : ax s = ax t) : s = t := by
  cases s <;> try contradiction
  case core s =>
    cases s <;> try contradiction
    cases t <;> try contradiction
    case core t =>
      cases t <;> try contradiction
      obtain ⟨x,y⟩ := D.pair.inj h
      simp only [OWLAxiom.core.injEq, Statement.sub.injEq]
      exact ⟨term_inj hs.1 x, term_inj hs.2 y⟩

/-- Any input in the stated fragment can be recovered uniquely from its
word. This also excludes collisions with syntax outside the fragment. -/
theorem source_unique {o u : OWLSource p.vocab}
    (axs : ∀ k ∈ o.axioms, inclusion p limit k)
    (lx : allowed p limit o.lhs) (rx : allowed p limit o.rhs)
    (h : (source o).word = (source u).word) : o = u := by
  obtain ⟨as, pair⟩ := D.pair.inj (D.word_inj h)
  obtain ⟨l, r⟩ := D.pair.inj pair
  have a := seq_eq (fun x hx => ax_inj (axs x hx)) as
  have b := term_inj lx l
  have c := term_inj rx r
  cases o
  cases u
  exact OWLSource.mk.injEq .. |>.mpr ⟨a, b, c⟩

end Code

namespace Emit
open Prog

def offset (i : Prog) (k : Nat) := bin .add (bin .mul (num 4) i) (num k)
def stageAt (i : Prog) := tag 1 (offset i 2)
def bitAt (i b : Prog) := tag 1 (bin .add (offset i 3) b)
def clauseAt (j : Prog) := tag 1 (offset j 5)
def andC (c e : Prog) := node (num 3) c e
def dia (c : Prog) := tag 4 c
def someC (s : Role) (c : Prog) := node (num 5) (lit (Code.role s)) c
def check (p : Fragment) (c : Prog) :=
  match p with
  | .universal => someC .top c
  | .nominal => someC r (someC r c)

def all := bin .chain (num 3) (both (num 0) (map copy.right (dia (clauseAt current.left))))
def choose (b : Prog) :=
  both (stageAt current) (dia (andC (stageAt (bin .add current (num 1))) (bitAt current b)))
def choices := bind copy.left (array [choose (num 0), choose (num 1)])
def endpoint := tag 1 (num 1)
def marks (p : Fragment) :=
  bind copy.right (map current.right
    (both (andC (check p (bitAt current.left current.right)) (dia endpoint))
      (clauseAt current.outer.left)))
def main (p : Fragment) :=
  both (both (stageAt (op .length copy.left)) (check p endpoint))
    (both (both (check p all) (tag 1 (num 0))) (append choices (marks p)))

def give (c : Prog) :=
  both c (someC r (andC (lit (Code.term a)) (someC r c)))
def additional : Fragment → Prog
  | .universal => num 0
  | .nominal =>
    let bits := bind copy.left (array [bitAt current (num 0), bitAt current (num 1)])
    both (lit (Code.ax (.core link))) (map (both endpoint (both all bits)) (give current))

def program (p : Fragment) :=
  both (append (additional p) (main p)) (both (stageAt (num 0)) (tag 1 (num 0)))

private theorem pair_eq {a b c d : D} (h : a = b) (g : c = d) :
    D.pair a c = D.pair b d := by rw [h, g]

private theorem all_eval (φ : CNF n m) :
    all.run (Code.cnf φ) = Code.term (v := v) (allClauses (List.finRange m)) := by
  have labels := map_eval (Code.cnf φ) copy.right (dia (clauseAt current.left))
    (Code.row φ) (List.finRange m) (fun j => Code.term (v := v) (.diamond (clause j)))
    rfl (fun _ _ => rfl)
  simp only [all, run_bin, run_both, run_num, labels, Op.run, D.fst, D.snd, D.list_seq]
  generalize List.finRange m = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, D.chain, allClauses, Code.term, ih]

private theorem additional_eval (p : Fragment) (φ : CNF n m) :
    (additional p).run (Code.cnf φ) =
      D.seq (fun s => Code.ax (.core s)) (extra p n m) := by
  cases p with
  | universal => rfl
  | nominal =>
    rw [additional, extra, D.seq, run_both]
    refine congrArg (D.pair _) (map_to (a := Code.term) ?_ (fun _ _ => rfl))
    rw [fillers, D.seq, D.seq, run_both, run_both, all_eval]
    exact congrArg (D.pair _) (congrArg (D.pair _)
      (bind_to (a := Code.index) rfl (fun _ _ => rfl)))

private theorem main_eval (p : Fragment) (φ : CNF n m) :
    (main p).run (Code.cnf φ) = D.seq (fun s => Code.ax (.core s)) (laws p φ) := by
  have count : (op .length copy.left).run (Code.cnf φ) = D.num n := by
    rw [run_op, Code.cnf, run_left, run_copy, D.fst, seq_len, List.length_finRange]
  rw [main, laws, run_both, run_both, D.seq, D.seq]
  refine pair_eq ?_ (pair_eq ?_ (app_eval ?_ ?_))
  · rw [stageAt, run_tag, offset, run_bin, run_bin, count]
    cases p <;> rfl
  · have h := all_eval (v := p.vocab) φ
    cases p <;> simp only [check, someC, run_both, run_node, h] <;> rfl
  · exact bind_to (a := Code.index) rfl (fun _ _ => rfl)
  · refine bind_to (a := Code.row φ) rfl ?_
    intro j _
    refine map_to (a := Code.literal) rfl ?_
    intro l _
    cases p <;> rfl

theorem program_eval (p : Fragment) (φ : CNF n m) :
    (program p).run (Code.cnf φ) = Code.source (encode p φ) := by
  rw [program, run_both, Code.source, encode, D.seq_map]
  exact pair_eq (app_eval (additional_eval p φ) (main_eval p φ)) rfl

end Emit

/-- A polynomial-time transducer for each fragment, uniform in the number of
variables, clauses and occurrences. The target is the complete encoded OWL
input, including the two atomic classes in the query. -/
theorem polynomial_reduction (p : Fragment) :
    ∃ f, ModalDL.Transducer.PolyTime f ∧ ∀ {n m} (φ : CNF n m),
      f (Code.cnf φ) = Code.source (encode p φ) ∧
      (ConstantEntails (encode p φ) (data p) ↔ Sat φ) :=
  ⟨(Emit.program p).run, ModalDL.Transducer.implement ⟨_, fun _ => rfl⟩,
    fun φ => ⟨Emit.program_eval p φ, constant_iff_sat p φ _⟩⟩

end ModalEL.ConstantDomain
