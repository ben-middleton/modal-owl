import ModalDL.Verifier.Space

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {m n k : Nat} {t : Theory s m} {b : Bank (Node s m)} {u : D}

def maxEntries (k : Nat) := records (System.colCount k k) (k*k) k
def maxBits (k : Nat) := bits (System.colCount k k) (k*k) k

theorem maxPoly : Polynomial maxEntries ∧ Polynomial maxBits :=
  bounds_poly (System.col_poly .var .var) (.mul .var .var) .var

def colourCost (k : Nat) := 1+k+(1+(1+shades k)+(1+(quota k+1)))
def edgeCost (k : Nat) := 1+colourCost k+(1+(1+k+k)+1)
def starCost (k : Nat) := 1+colourCost k+(1+k+k*edgeCost k)
def rowCost (k : Nat) := 1+k+k*(2+k+k+k)
def itemCost (k : Nat) := 1+(1+starCost k+(3+maxBits k))+rowCost k
def bookCost (k : Nat) := 1+maxEntries k+maxEntries k*itemCost k

theorem shades_poly : Polynomial shades :=
  .add (.add .var (.mul .var .var)) (.const 1)
theorem quota_poly : Polynomial quota := .add (.mul (.const 6) .var) (.const 1)

theorem book_poly : Polynomial bookCost := by
  have c : Polynomial colourCost :=
    .add (.add (.const 1) .var) (.add (.add (.const 1) (.add (.const 1) shades_poly))
      (.add (.const 1) (.add quota_poly (.const 1))))
  have e : Polynomial edgeCost :=
    .add (.add (.const 1) c) (.add (.add (.const 1) (.add (.add (.const 1) .var) .var)) (.const 1))
  have s : Polynomial starCost := .add (.add (.const 1) c)
    (.add (.add (.const 1) .var) (.mul .var e))
  have r : Polynomial rowCost := .add (.add (.const 1) .var)
    (.mul .var (.add (.add (.add (.const 2) .var) .var) .var))
  have i : Polynomial itemCost := .add (.add (.const 1) (.add (.add (.const 1) s)
    (.add (.const 3) maxPoly.2))) r
  exact .add (.add (.const 1) maxPoly.1) (maxPoly.1.mul i)

theorem dimensions {p q r} (a : p ≤ k) (e : q ≤ k*k) (j : r ≤ k) :
    records (System.colCount p r) q r ≤ maxEntries k ∧
    bits (System.colCount p r) q r ≤ maxBits k := by
  have g := bounds_poly (System.col_poly .var (.const r)) (.const q) (.const r)
  have h := bounds_poly (.const (System.colCount k r)) .var (.const r)
  have i := bounds_poly (System.col_poly (.const k) .var) (.const (k*k)) .var
  exact ⟨Nat.le_trans (g.1.mono a) (Nat.le_trans (h.1.mono e) (i.1.mono j)),
    Nat.le_trans (g.2.mono a) (Nat.le_trans (h.2.mono e) (i.2.mono j))⟩

theorem size_bound {s : Size} (h : ∀ i, s=.few i → i<2^n) (e : n≤k) :
    (Code.size s).mass ≤ 3+k := by
  cases s with
  | many => simp [Code.size,D.mass]
  | few r =>
    have z := Time.log_mono_pow (Nat.le_of_lt (h r rfl))
    rw [Code.size,D.mass]; omega

theorem data_bound {f : Nat → Nat} (g : 2^n ≤ k) (j : 2^(f (Data.size n)) ≤ k) :
    Data.cost f n ≤ rowCost k := by
  have l := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n))) g
  exact Nat.add_le_add (Nat.add_le_add_left g 1)
    (Nat.mul_le_mul g (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left l _) l) j))

variable (h : Fits t b u n) (g : 2^n ≤ k)
include h g

theorem colour_bound {c : Class D (degree t)} (l : c.raw ∈ colours t b) :
    (Code.tint c).mass ≤ colourCost k := by
  have r := Nat.le_trans h.limit g
  have s := Nat.le_trans (Nat.log2_le_self c.colour.val)
    (Nat.le_trans (Nat.le_of_lt c.colour.isLt) (shades_poly.mono r))
  have i := Nat.le_trans (Nat.log2_le_self c.number.val)
    (Nat.le_trans (Nat.le_of_lt c.number.isLt) (Nat.succ_le_succ (quota_poly.mono r)))
  have y := h.mask l
  have z := Nat.lt_two_pow_self (n:=n)
  simp only [Code.tint,D.mass,Enc.fin,colourCost]
  omega

theorem arrow_bound {i : Arrow (Class D (degree t)) Edge}
    (a : i.edge ∈ pairs s m) (l : i.dest.raw ∈ colours t b) :
    (Code.arrow Code.tint i).mass ≤ edgeCost k := by
  have u := colour_bound h g l
  have z := h.edge a
  have := Nat.lt_two_pow_self (n:=n)
  rw [Code.arrow,D.mass,D.mass,D.switch_mass,edgeCost]; omega

theorem star_bound {a : Star (Class D (degree t)) Edge} (x : a.src.raw ∈ colours t b)
    (y : ∀ i ∈ a.list, i.edge ∈ pairs s m ∧ i.dest.raw ∈ colours t b)
    (v : a.list.length ≤ degree t) : (Code.star Code.tint a).mass ≤ starCost k :=
  Nat.add_le_add (Nat.add_le_add_left (colour_bound h g x) 1)
    (D.seq_bound _ (Nat.le_trans v (Nat.le_trans h.limit g))
      (fun _ l => arrow_bound h g (y _ l).1 (y _ l).2))

theorem book_bound {d : DataMap} {ys : Book (degree t)}
    (e : Global t b (ys.map Prod.fst)) (z : smallTable t b d (ys.map Prod.fst))
    (v : ∀ w ∈ ys, w.2.mass ≤ rowCost k) :
    (D.seq Code.decorated ys).mass ≤ bookCost k := by
  have l := Nat.le_trans h.limit g
  have j := Nat.le_trans h.colours g
  have p := Nat.le_trans h.pairs (Nat.mul_le_mul g g)
  obtain ⟨r,w⟩ := dimensions j p l
  have f : ys.length ≤ maxEntries k := by simpa using Nat.le_trans z.1 r
  apply D.seq_bound _ f
  intro i hi
  have m : i.1 ∈ ys.map Prod.fst := List.mem_map_of_mem hi
  obtain ⟨a,u⟩ := z.2.2 i.1 m
  have t := star_bound h g a u (e.1.valid i.1 m).length
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_left t 1) (size_bound (z.2.1 _ m).2 w)) 1) (v i hi)

end ModalDL.Verifier
