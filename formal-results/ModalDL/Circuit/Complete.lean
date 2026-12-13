import ModalDL.Circuit.Sound

/-! Guessing a tree uses at most two commands per unit of mass.
The command sequence is compiled by induction, right subtree first,
with a uniform time bound for every intermediate configuration. -/
namespace ModalDL.Circuit.Engine
open Time Stack

variable {c : Engine} {v : Prog} {p : Nat → Nat} {x s : D} {n k : Nat}

def Generate (c : Engine) (x s z : D) (limit : Nat) :=
  ∃ m, m≤limit ∧ (machine c).Run m (config c .ready (store x s)) (config c .ready (store x z))

theorem Generate.more {z} (h : Generate c x s z n) (e : n≤k) : Generate c x s z k := by
  obtain ⟨m,g,r⟩ := h
  exact ⟨m,Nat.le_trans g e,r⟩

theorem Generate.thenDo {y z} (h : Generate c x s y n) (e : Generate c x y z k) :
    Generate c x s z (n+k) := by
  obtain ⟨m,g,r⟩ := h
  obtain ⟨i,u,t⟩ := e
  exact ⟨m+i,Nat.add_le_add g u,r.join t⟩

theorem build (g : ∀ i, Realizes v i (c i) p) (hp : Polynomial p) (a : Action)
    (h : 1+x.mass+s.mass ≤ k) : Generate c x s (a.apply s) (1+p k) := by
  obtain ⟨n,b,t⟩ := g (.build a) x s
  refine ⟨n+1,by have := hp.mono h; omega,?_⟩
  exact .step (transition (.begin (.build a) (read (store x s)) (by simp)))
    (run (c:=c) (i:=.build a) t)

theorem number (g : ∀ i, Realizes v i (c i) p) (hp : Polynomial p)
    (a : Nat) (h : 1+x.mass+s.mass+2*(D.num a).mass ≤ k) :
    Generate c x s (.pair (.num a) s) ((1+(bin a).length)*(1+p k)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : a=0
    · subst a
      rw [bin_zero,List.length_nil,Nat.one_mul]
      exact build g hp .zero (by omega)
    have d : a/2<a := by omega
    have b : (D.num (a/2)).mass ≤ (D.num a).mass := by
      have := half_length e
      have := width a e
      have := log_le (a/2)
      simp only [D.mass]; omega
    have z := ih _ d (by omega)
    have l : 1+x.mass+(D.pair (.num (a/2)) s).mass ≤ k := by
      rw [D.mass]
      have := (D.num a).pos
      omega
    have t := z.thenDo (build g hp (.digit (low a)) l)
    have u : 2*(a/2)+a%2=a := by omega
    rw [half_length e,← Nat.add_assoc,Nat.add_mul,Nat.one_mul]
    simpa only [Action.apply,D.fst,D.snd,D.number,norm,u] using t

theorem generate (g : ∀ i, Realizes v i (c i) p) (hp : Polynomial p)
    (d : D) (h : 1+x.mass+s.mass+2*d.mass ≤ k) :
    Generate c x s (.pair d s) (2*d.mass*(1+p k)) := by
  induction d generalizing s with
  | num a =>
    refine (number g hp a h).more (Nat.mul_le_mul_right _ ?_)
    rw [D.mass]; have := small a; omega
  | pair a b ih jh =>
    rw [D.mass] at h
    have r := jh (s:=s) (by omega)
    have l := ih (s:=.pair b s) (by rw [D.mass]; omega)
    have e : 1+x.mass+(D.pair a (.pair b s)).mass ≤ k := by rw [D.mass,D.mass]; omega
    have z := (r.thenDo l).thenDo (build g hp .combine e)
    refine z.more ?_
    rw [D.mass,← Nat.add_mul,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

def charge (p : Nat → Nat) (k : Nat) := p k+2*k*(1+p k)+(p k+2)
theorem charge_poly (h : Polynomial p) : Polynomial (charge p) :=
  .add (.add h (.mul (.mul (.const 2) .var) (.add (.const 1) h))) (.add h (.const 2))

theorem complete (g : ∀ i, Realizes v i (c i) p) (hp : Polynomial p)
    (d : D) (y : v.run (.pair x d)=.num 1) (h : 2+x.mass+2*d.mass ≤ k) :
    (machine c).Accepts x.word (charge p k) := by
  obtain ⟨u,a,j⟩ := g .start x (.num 0)
  have l : 1+x.mass+(D.num 0).mass+2*d.mass ≤ k := by rw [D.zero]; omega
  obtain ⟨b,i,m⟩ := generate g hp d l
  let s := D.pair d (.num 0)
  obtain ⟨r,z,t⟩ := g .test x s
  have e : top (read (result v x s))=true := by
    change decide (v.run (.pair x d)=.num 1)=true
    exact decide_eq_true y
  have f : (machine c).Run (r+1+1) (config c .ready (store x s))
      (config c .yes (result v x s)) := by
    apply Machine.Run.step (transition (.begin .test (read (store x s)) (by simp)))
    exact (run (c:=c) (i:=.test) t).join (.step (transition (.halt e)) (.done _))
  have t' := ((run (c:=c) (i:=.start) j).join m).join f
  apply (Machine.accepts_iff ..).mpr
  rw [load]
  refine ⟨_,t'.pad ?_,rfl⟩
  have := hp.mono (show 1+x.mass+(D.num 0).mass ≤ k by omega)
  have := hp.mono (show 1+x.mass+s.mass ≤ k by unfold s; rw [D.mass]; have := d.pos; omega)
  have := Nat.mul_le_mul_right (1+p k) (show 2*d.mass≤2*k by omega)
  unfold charge; omega

end ModalDL.Circuit.Engine
