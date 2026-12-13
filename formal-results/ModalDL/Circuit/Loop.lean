import ModalDL.Circuit.Branch

/-! A trace is a sequence of words with a continuation bit. A
polynomial bound on both the number of iterations and the individual
words suffices for polynomial time, even when the loop body has a
higher-degree polynomial bound. -/
namespace ModalDL.Circuit
open Controller
variable {I J : Type} {a b : J → Word} {u v w : Word} {m n k l : Nat}

inductive Chain (a b : J → Word) (limit : Nat) : Word → Nat → Word → Prop
  | refl (x) : Chain a b limit x 0 x
  | next (j : J) {n w} (bound : (a j).length ≤ limit) : Chain a b limit (b j) n w →
      Chain a b limit (true::a j) (n+1) w

theorem Chain.step (j : J) (h : (a j).length ≤ k) :
    Chain a b k (true::a j) 1 (b j) := .next j h (.refl _)

theorem Chain.trans (h : Chain a b k u n v) (g : Chain a b k v m w) :
    Chain a b k u (n+m) w := by
  induction h with
  | refl => simpa using g
  | next j l _ ih =>
    rw [Nat.succ_add]; exact .next j l (ih g)

theorem Chain.mono (h : Chain a b k u n v) (e : k ≤ l) : Chain a b l u n v := by
  induction h with
  | refl => exact .refl _
  | next j p _ ih => exact .next j (Nat.le_trans p e) ih

def repeatBody (c : Controller) := seq (loop top (seq pop c)) pop

theorem simulate {c : Controller} {f : Nat → Nat} (hf : Polynomial f)
    (g : ∀ j, Under c (a j) (b j) (f (a j).length))
    (h : Chain a b k u n (false::v)) : Under (repeatBody c) u v (n*(2+f k)+2) := by
  suffices ∀ w, Chain a b k u n w → w=false::v →
      ∃ r, r ≤ n*(2+f k)+1 ∧ ∀ x y z, (loop top (seq pop c)).Run
        (pack u x,y,z) r (pack (false::v) x,y,z) by
    obtain ⟨r,e,a⟩ := this _ h rfl
    exact ⟨r+1,by omega,fun x y z => (a x y z).thenDo (pop_run ..)⟩
  intro w p
  clear h
  induction p with
  | refl => rintro rfl; exact ⟨1,by omega,fun _ _ _ => stop _ rfl⟩
  | @next j n w k' _ ih =>
    intro e
    obtain ⟨r,d,y⟩ := ih e
    obtain ⟨s,l,z⟩ := (g j).mono (hf.mono k')
    refine ⟨1+s+r+1,?_,fun x v b => again rfl ((pop_run ..).thenDo (z x v b)) (y x v b)⟩
    rw [Nat.succ_mul]; omega

theorem Fast.loop {x y z : I → Word} {p q : Nat → Nat}
    (start : Fast x z) (body : Fast a b) (hp : Polynomial p) (hq : Polynomial q)
    (g : ∀ i, ∃ n, n ≤ p (x i).length ∧
      Chain a b (q (x i).length) (z i) n (false::y i)) : Fast x y := by
  obtain ⟨c,f,hf,v⟩ := start
  obtain ⟨d,r,hr,w⟩ := body
  refine ⟨c.seq (repeatBody d),_,hf.add (.add (.mul hp (.add (.const 2) (hr.comp hq))) (.const 2)),?_⟩
  intro i
  obtain ⟨n,k,e⟩ := g i
  exact (v i).seq ((simulate hr w e).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ k) _))

end ModalDL.Circuit
