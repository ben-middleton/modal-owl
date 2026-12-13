import ModalDL.Verifier.Data

/-! A data certificate carries an opaque proof tree for every occupied
column. The other columns determine its threshold. -/
namespace ModalDL.Verifier.Data
open DL Roles Target Time Prog Decision Certificate Certificate.Values Balance
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {x u y w : D} {p z v q : Prog} {d : Datatypes} {a : Col} {xs : List Col}
  {f : Nat → Nat}

def col (a : D) : Col := (a.left.left,a.left.right)
def items (y : D) := y.list.map col
def inspect (a : Prog) := both a.left.left a.left.right
def read (z : Prog) := map (list z) (inspect current)
def submit (v p w z : Prog) :=
  bothTrue (row p w (read z)) (allIn (list z)
    (after v (both (call (outer p) (outer (read z)) (inspect current)) current.right)))

noncomputable def Certified (v : Prog) (t : Theory s m) (u w y : D) :=
  Values.Row t w (items y) ∧ ∀ a ∈ y.list,
    v.run (.pair (request u (Values.pattern t (col a)) (Values.amount t (items y) (col a))) a.right)=.num 1

theorem read_eval (h : z.run x=y) : (read z).run x=.seq encode (items y) :=
  map_to (list_eval h) (fun _ _ => rfl)

theorem submit_eval (v : Prog) (g : p.run x=input t b u) (k : q.run x=w) (h : z.run x=y) :
    Yes (submit v p q z) x (Certified v t u w y) := by
  apply (row_eval g k (read_eval h)).and
  apply all_ok (list_eval h)
  intro a _
  have e : (inspect current).run (.pair x a)=encode (col a) := rfl
  rw [Yes,run_after,run_both,id_eq,call_eval (out g) (out (read_eval h)) e]
  exact Iff.rfl

theorem correct (hv : Verifies v f .single (capacity d)) (h : Certified v t u w y) :
    ∃ r, DataOK t (d u) w r := by
  refine Values.realize h.1 ?_
  intro a k
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp k
  exact (hv (u,_,_) trivial).1 c.right (h.2 _ hc)

/-- The capacity request uses one copy of each occurring range and
one polarity bit per occurrence. The mask itself is never sent. -/
theorem vector_mass (rs : List Nat) (w : D) :
    (D.seq signed (vector rs w)).mass ≤ 3*(D.seq D.num rs).mass := by
  induction rs with
  | nil => simp [vector,D.seq]
  | cons i rs ih =>
    rw [show vector (i::rs) w=(i, (open Classical in decide (bit w i)))::vector rs w from rfl,
      D.seq,D.mass,signed,D.mass,D.switch_mass,D.seq]
    simp only [D.mass]
    omega

def size (n : Nat) := 2+n+(3*n+(1+n))
theorem size_poly : Polynomial size :=
  .add (.add (.const 2) .var) (.add (.mul (.const 3) .var) (.add (.const 1) .var))

theorem request_bound {n} (h : u.mass ≤ n)
    (k : (D.seq D.num (Values.ranges t)).mass ≤ n) (l : xs.length ≤ 2^n) (a) :
    (request u (Values.pattern t a) (Values.amount t xs a)).mass ≤ size n := by
  have j := Time.log_mono_pow (Nat.le_trans (take_le xs (fun r => Values.pattern t r=Values.pattern t a)) l)
  have g := vector_mass (Values.ranges t) a.1
  simp only [request,Values.pattern,Values.amount,D.mass,size] at *
  omega

def cost (f : Nat → Nat) (n : Nat) := 1+2^n+2^n*(2+n+n+2^(f (size n)))

theorem complete (hv : Verifies v f .single (capacity d)) (hf : Polynomial f)
    {n} (h : u.mass ≤ n) (k : (D.seq D.num (Values.ranges t)).mass ≤ n)
    (l : (D.seq Enc.field (Values.fields t)).mass ≤ n) (j : degree t ≤ 2^n)
    (g : ∃ r, DataOK t (d u) w r) :
    ∃ y, Certified v t u w y ∧ y.mass ≤ cost f n := by
  obtain ⟨xs,hx,e,len,g⟩ := (Values.correct ..).mp g
  have small := Nat.le_trans len j
  let run (a : Col) (z : D) :=
    v.run (.pair (request u (Values.pattern t a) (Values.amount t xs a)) z)=.num 1
  have proof (a : Col) (ha : a ∈ xs) : ∃ z : D, run a z ∧ z.mass ≤ 2^(f (size n)) := by
    obtain ⟨z,b,r⟩ := (hv (u,Values.pattern t a,Values.amount t xs a) trivial).2 (e a ha)
    exact ⟨z,r,Nat.le_trans b (Nat.pow_le_pow_right (by decide)
      (hf.mono (request_bound h k small a)))⟩
  open Classical in
    let attach (a) := D.pair (encode a) (if h : a ∈ xs then (proof _ h).choose else .num 0)
    have info (a) (ha : a ∈ xs) : run a (attach a).right ∧
        (attach a).right.mass ≤ 2^(f (size n)) := by
      simpa only [attach,D.snd,dif_pos ha] using (proof _ ha).choose_spec
    have clean : items (.seq attach xs)=xs := by
      simp [items,attach,col,encode,List.map_map,Function.comp_def]
    refine ⟨.seq attach xs,⟨by rw [clean]; exact hx,?_⟩,?_⟩
    · intro r hr
      rw [clean]
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp (by simpa using hr : r ∈ xs.map attach)
      exact (info a h).1
    · apply D.seq_bound attach small
      intro a ha
      have b := (info a ha).2
      have e := Nat.le_trans (g _ ha).1 k
      have a' := Nat.le_trans (g _ ha).2 l
      dsimp only [attach,D.snd,encode,D.mass] at b ⊢
      omega

end ModalDL.Verifier.Data
