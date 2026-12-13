import ModalDL.Time.Sweep

/-! Bounded iteration is available to the background deterministic
and certificate algorithms. Padding supplies both a unary clock and
storage for a machine configuration. -/
namespace ModalDL.Time

def iterate (step : D → D) (space : Nat) : Nat → D → D
  | 0, x => x
  | k+1, x => iterate step space k (fit space (step x))

def iterateCost (step : D → D) (time : D → Nat) (space : Nat) : Nat → D → Nat
  | 0, _ => 1
  | k+1, x => 1+time x+(step x).mass+iterateCost step time space k (fit space (step x))

theorem iterate_bound (step : D → D) (time : D → Nat) {p} (g : Polynomial p)
    (h : ∀ x, (step x).mass ≤ p x.mass ∧ time x ≤ p x.mass)
    (space k) (x : D) (a : x.mass ≤ space) :
    (iterate step space k x).mass ≤ space ∧
    iterateCost step time space k x ≤ 1+k*(1+2*p space) := by
  induction k generalizing x with
  | zero => simp [iterate,iterateCost,a]
  | succ k ih =>
    obtain ⟨b,c⟩ := ih _ (fit_bound (step x) space (Nat.lt_of_lt_of_le x.pos a))
    exact ⟨b,by
      rw [iterateCost,Nat.succ_mul]
      obtain ⟨u,v⟩ := h x
      have := g.mono a
      omega⟩

end ModalDL.Time
