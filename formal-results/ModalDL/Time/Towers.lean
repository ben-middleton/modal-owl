import ModalDL.Time.Classes

namespace ModalDL.Time
variable (l : Level)

theorem Level.dominates (n) : n < l.tower n := by
  cases l with
  | single => exact Nat.lt_two_pow_self
  | double => exact Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem Level.sum (a b : Nat) : l.tower a + l.tower b ≤ l.tower (a+b+1) := by
  have grow (n) : l.tower n + l.tower n ≤ l.tower (n+1) := by
    cases l with
    | single => simp [tower,Nat.pow_succ,Nat.mul_two]
    | double =>
      rw [tower,tower,← Nat.mul_two,← Nat.pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos n
      omega
  exact Nat.le_trans (Nat.add_le_add (l.mono (Nat.le_add_right ..))
    (l.mono (Nat.le_add_left ..))) (grow (a+b))

theorem Level.product (a b : Nat) : l.tower a * l.tower b ≤ l.tower (a+b+1) := by
  cases l with
  | single =>
    simp only [tower,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  | double =>
    simp only [tower,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (Level.single.sum a b)

theorem Level.absorb {p q : Nat → Nat} (hp : Polynomial p) (hq : Polynomial q) :
    ∃ r, Polynomial r ∧ ∀ n, p (l.tower (q n)) ≤ l.tower (r n) := by
  induction hp with
  | var => exact ⟨_,hq,fun _ => Nat.le_refl _⟩
  | const k => exact ⟨_,.const k,fun _ => Nat.le_of_lt (l.dominates k)⟩
  | add _ _ ih jh =>
    obtain ⟨a,p,h⟩ := ih
    obtain ⟨b,q,k⟩ := jh
    exact ⟨_,.add (p.add q) (.const 1),fun n =>
      Nat.le_trans (Nat.add_le_add (h n) (k n)) (l.sum (a n) (b n))⟩
  | mul _ _ ih jh =>
    obtain ⟨a,p,h⟩ := ih
    obtain ⟨b,q,k⟩ := jh
    exact ⟨_,.add (p.add q) (.const 1),fun n =>
      Nat.le_trans (Nat.mul_le_mul (h n) (k n)) (l.product (a n) (b n))⟩

/-- One bound covers the guess, the cost of reading it and the
deterministic check on every branch of admissible length. -/
theorem Decision.Member.time {P : Decision} (h : Decision.Member l P) :
    ∃ v p q, Polynomial p ∧ Polynomial q ∧ ∀ x, P.legal x →
      let n := (P.code x).mass
      (P.yes x ↔ ∃ c : D, c.mass ≤ l.tower (p n) ∧ Prog.run v (.pair (P.code x) c) = .num 1) ∧
      (∀ c : D, c.mass ≤ l.tower (p n) →
        c.mass + v.time (.pair (P.code x) c) ≤ l.tower (q n)) := by
  obtain ⟨v,p,hp,g⟩ := h
  have bound : Polynomial (fun n => n+p n+1) := .add (.add .var hp) (.const _)
  obtain ⟨q,hq,budget⟩ := l.absorb (Polynomial.var.add v.poly) bound
  refine ⟨v,p,q,hp,hq,?_⟩
  intro x hx
  obtain ⟨sound,complete⟩ := g x hx
  refine ⟨⟨complete,fun ⟨c,_,yes⟩ => sound c yes⟩,?_⟩
  intro c hc
  have m : (D.pair (P.code x) c).mass ≤ l.tower ((P.code x).mass+p (P.code x).mass+1) :=
    Nat.le_trans (Nat.add_le_add
      (show 1+(P.code x).mass ≤ l.tower (P.code x).mass by have := l.dominates (P.code x).mass; omega)
      hc) (l.sum ..)
  refine Nat.le_trans (Nat.add_le_add ?_ (Nat.le_trans (v.bounded _).2 (v.poly.mono m)))
    (budget (P.code x).mass)
  exact Nat.le_trans (Nat.le_add_left ..) m

end ModalDL.Time
