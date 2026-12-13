import ModalDL.Verifier.Bound

namespace ModalDL.Verifier
open DL Roles Target Time Prog Decision Certificate Graph Balance
variable {s : Sig} {m n : Nat} {t : Theory s m} {b : Bank (Node s m)} {u : D}
  {d : Datatypes} {v : Prog} {f : Nat → Nat}

def ceiling (f : Nat → Nat) (n : Nat) := 2^n + 2^(f (Data.size n))

theorem budget (hf : Polynomial f) : ∃ p, Polynomial p ∧ ∀ n,
    bookCost (ceiling f n) ≤ 2^(p n) := by
  obtain ⟨p,h,k⟩ := Level.single.absorb book_poly
    ((Polynomial.var.add (hf.comp Data.size_poly)).add (.const 1))
  exact ⟨p,h,fun n => Nat.le_trans (book_poly.mono (Level.single.sum n (f (Data.size n)))) (k n)⟩

theorem complete (hv : Verifies v f .single (Certificate.capacity d)) (hf : Polynomial f)
    (a : Fits t b u n) (g : OrdinaryProfile t) (h : b.correct (target t)) (k : Consistent (d u) t) :
    ∃ y : D, y.mass ≤ bookCost (ceiling f n) ∧
      (program v).run (.pair (input t b u) y)=.num 1 := by
  obtain ⟨xs,ok,sz⟩ := (Certificate.correct _ g h).mp k
  obtain ⟨ys,p,e,w⟩ := decorate ok hv hf a.schema a.ranges a.fields a.limit
  subst xs
  refine ⟨_,?_,accepts p⟩
  have i : 2^n ≤ ceiling f n := Nat.le_add_right ..
  have j : 2^(f (Data.size n)) ≤ ceiling f n := Nat.le_add_left ..
  exact book_bound a i p.1 (d:=d u) sz
    (fun y e => Nat.le_trans (w _ e) (data_bound i j))

/-- Membership for the explicit-automata ordinary input is derived
from the positive unary datatype capacity problem alone. -/
theorem upper (a : Member .single (Certificate.capacity d)) :
    Member .single (ordinary d .single) := by
  obtain ⟨v,f,hf,hv⟩ := a
  obtain ⟨p,hp,l⟩ := fits
  obtain ⟨r,hr,w⟩ := budget hf
  refine ⟨program v,_,hr.comp hp,?_⟩
  rintro ⟨u,s,m,t,_|b⟩ ⟨g,h⟩
  · contradiction
  change OrdinaryProfile t at g
  change b.correct (target t) at h
  refine ⟨fun y k => sound (u:=u) hv g h k,?_⟩
  intro k
  obtain ⟨y,f,k⟩ := complete hv hf (l t b u) g h k
  exact ⟨y,Nat.le_trans f (w _),k⟩

end ModalDL.Verifier
