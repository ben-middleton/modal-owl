import ModalDL.Data.Numeric

/-! The certificate may be any tree with sufficiently many list
entries. A shorter certificate can only remove candidates. Every
index is checked against the pool before its sign is interpreted. -/
namespace ModalDL.Numeric
open DL Time Prog OWL Verifier Certificate Balance Decision

def pool (p : Prog) := bin .range (op .length p) p
def testOne (points v : Prog) :=
  bothTrue (negate (leq (op .length points) current.left))
    (same (named points current.left v) current.right)

def verify := leq copy.left.right.right
  (count (pool copy.right) (allIn (outer copy.left.right.left)
    (testOne (outer (outer (pool copy.right))) (outer current))))

def fits (n : Nat) (p : Pattern) (v : Nat) :=
  ∀ a ∈ p, a.1 < n ∧ (holds a.1 v ↔ a.2=true)

theorem range {c : D} : (pool copy.right).run (.pair x c) = .indices c.list.length := by
  simp only [pool,run_bin,run_op,run_right,run_copy,Time.Op.run,D.snd,D.fst,D.number,
    Nat.min_eq_left c.length_le]

theorem one {g f : Prog} {v n : Nat} {x : D} (a : Nat × Bool)
    (h : g.run (.pair x (signed a))=.indices n) (e : f.run (.pair x (signed a))=.num v) :
    Yes (testOne g f) (.pair x (signed a)) (a.1<n ∧ (holds a.1 v ↔ a.2=true)) := by
  have l : (op .length g).run (.pair x (signed a)) = .num n := by
    rw [run_op,h]; simp [Time.Op.run,D.indices]
  have t : current.left.run (.pair x (signed a))=.num a.1 := rfl
  have u : Yes (negate (leq (op .length g) current.left)) (.pair x (signed a)) (a.1<n) :=
    (le l t).not.congr (by omega)
  by_cases k : a.1<n
  · exact u.and ((named_eval h t e k).iff (isTrue rfl))
  · unfold testOne
    apply Yes.of_no _ (fun e => k e.1)
    rw [bothTrue,run_test,Verifier.yes,run_num,if_neg (mt u.mp k)]
    simp [no]

theorem verify_spec (u : D) (p : Pattern) (k : Nat) (c : D) :
    Yes verify (.pair (request u p k) c)
      (Count k (fun v => v ∈ List.range c.list.length ∧ fits c.list.length p v)) := by
  apply Yes.congr _ (available (in_part List.nodup_range (fits c.list.length p)) k).symm
  change Yes _ _ (k ≤ takeCount _ _)
  apply le rfl
  apply counted (range (x:=request u p k) (c:=c))
  intro v _
  apply all_ok (f:=signed) (xs:=p) rfl
  intro a _
  exact one _ (out (out range)) rfl

theorem exp (z : Nat) {n} (h : (D.num z).mass ≤ n) : z < 2^n := by
  rw [D.mass] at h
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem small (u : D) (p : Pattern) (k : Nat) (a : Nat × Bool) (h : a ∈ p) :
    a.1 < 2^(request u p k).mass := by
  have e := D.seq_member signed h
  rw [signed,D.mass] at e
  apply exp
  unfold request
  simp only [D.mass] at *
  omega

theorem directory_member : Member .single (capacity (interpretation directory)) := by
  have poly : Polynomial (fun n => 1+n+n*(1+n)) :=
    .add (.add (.const 1) .var) (.mul .var (.add (.const 1) .var))
  obtain ⟨q,g,b⟩ := Level.single.absorb poly
    ((Polynomial.var.add Polynomial.var).add (.const 1))
  refine ⟨verify,q,g,?_⟩
  rintro ⟨u,p,k⟩ _
  change (∀ c, verify.run (.pair (request u p k) c)=.num 1 → Count k (valid p)) ∧
    (Count k (valid p) → ∃ c : D, c.mass ≤ 2^(q (request u p k).mass) ∧
      verify.run (.pair (request u p k) c)=.num 1)
  constructor
  · intro c h
    exact count_mono (fun v hv a ha => (hv.2 a ha).2) ((verify_spec u p k c).mp h)
  intro t
  let n := (request u p k).mass
  have hi : ∀ a ∈ p, a.1 < 2^n := small u p k
  have hk : k < 2^n := by
    apply exp
    unfold n request
    simp only [D.mass] at *; omega
  let z := 2^n+k
  have bound : z ≤ 2^(n+n+1) :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hk) _) (Level.single.sum n n)
  refine ⟨.indices z,Nat.le_trans (D.indices_bound z) (Nat.le_trans (poly.mono bound) (b n)),?_⟩
  apply (verify_spec ..).mpr
  rw [D.indices,D.list_seq,List.length_map,List.length_range]
  exact count_mono (fun v hv => ⟨hv.1,fun a ha =>
    ⟨Nat.lt_of_lt_of_le (hi _ ha) (Nat.le_add_right ..),hv.2 a ha⟩⟩) (limited hi t)

end ModalDL.Numeric
