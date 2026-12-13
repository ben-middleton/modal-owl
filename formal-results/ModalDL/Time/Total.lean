import ModalDL.Time.Decisions

/-! A verifier for a problem with a promise gives an oracle on all
binary trees. Bound acceptance on malformed inputs by testing one or
two iterated binary logarithms of the certificate length. -/
namespace ModalDL.Time
open Decision Prog

theorem evaluate_poly {p : Nat → Nat} (h : Polynomial p) (f : Prog) :
    ∃ g : Prog, ∀ x, g.run x = .num (p (f.run x).nat) := by
  induction h with
  | var => exact ⟨bin .add f (num 0),fun x => by simp [Op.run]⟩
  | const n => exact ⟨num n,fun x => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨bin .add a b,fun x => by rw [run_bin,ha,hb]; rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨bin .mul a b,fun x => by rw [run_bin,ha,hb]; rfl⟩

def Level.logs : Level → Nat → Nat
  | .single, n => n.log2
  | .double, n => n.log2.log2

theorem log_mono_pow {a b} (h : a ≤ 2^b) : a.log2 ≤ b := by
  by_cases e : a = 0
  · rw [e,Nat.log2_zero]; omega
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt e,Nat.pow_succ]
  have := Nat.two_pow_pos b
  omega

theorem Level.bound_logs (l : Level) {a b} (h : a ≤ l.tower b) : l.logs a ≤ b := by
  cases l with
  | single => exact log_mono_pow h
  | double => exact log_mono_pow (log_mono_pow h)

theorem Level.logs_bound (l : Level) {a b} (h : l.logs a ≤ b) : a ≤ l.tower (b+1) := by
  have g {c d : Nat} (k : c.log2 ≤ d) : c < 2^(d+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ k))
  cases l with
  | single => exact Nat.le_of_lt (g h)
  | double => exact Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (show a.log2+1 ≤ 2^(b+1) from g h)))

def lengthTest (l : Level) (p : Prog) :=
  let a := op .log (op .mass copy.right)
  bin .le (match l with | .single => a | .double => op .log a) p

theorem Decision.Member.totalize {l : Level} {P : Decision} (h : Member l P) :
    ∃ L : D → Prop, Member l (language L) ∧ ∀ x, P.legal x → (L (P.code x) ↔ P.yes x) := by
  obtain ⟨v,p,hp,hv⟩ := h
  obtain ⟨g,hg⟩ := evaluate_poly hp (op .mass copy.left)
  let w := test (lengthTest l g) (num 1) v (num 0)
  have ok (x c : D) : w.run (.pair x c) = .num 1 ↔
      l.logs c.mass ≤ p x.mass ∧ v.run (.pair x c) = .num 1 := by
    rw [run_test,lengthTest.eq_def,run_bin,hg]
    cases l <;> simp [Op.run,Level.logs] <;> split <;> simp_all <;> omega
  let L (x) := ∃ c, w.run (.pair x c) = .num 1
  refine ⟨L,⟨w,_,hp.add (.const 1),?_⟩,?_⟩
  · intro x _
    refine ⟨fun c hc => ⟨c,hc⟩,?_⟩
    rintro ⟨c,hc⟩
    exact ⟨c,l.logs_bound ((ok x c).mp hc).1,hc⟩
  · intro x hx
    obtain ⟨a,b⟩ := hv x hx
    constructor
    · rintro ⟨c,hc⟩
      exact a c ((ok _ _).mp hc).2
    · intro y
      obtain ⟨c,hc,h⟩ := b y
      exact ⟨c,(ok _ _).mpr ⟨l.bound_logs hc,h⟩⟩

end ModalDL.Time
