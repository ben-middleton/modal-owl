import ModalDL.Verifier.Program

namespace ModalDL.Verifier
open DL Roles Target Time Prog Certificate Graph Balance
variable {s : Sig} {m n : Nat} {t : Theory s m} {b : Bank (Node s m)} {u : D}

structure Fits (t : Theory s m) (b : Bank (Node s m)) (u : D) (n : Nat) : Prop where
  schema : u.mass ≤ n
  keys : (D.seq Certificate.key (Certificate.keys t b)).mass ≤ n
  signs : (D.seq Certificate.key (Certificate.signs s m)).mass ≤ n
  ranges : (D.seq D.num (Values.ranges t)).mass ≤ n
  fields : (D.seq Enc.field (Values.fields t)).mass ≤ n
  limit : degree t ≤ 2^n

/-- Each of these directories is computed by a fixed polynomial program.
This avoids assuming unit cost for any name, state or threshold. -/
theorem fits :
    ∃ p, Polynomial p ∧ ∀ {s : Sig} {m : Nat} (t : Theory s m) (b : Bank (Node s m)) (u : D),
      Fits t b u (p (input t b u).mass) := by
  let gs := [copy.left,keyList copy,signList copy,Data.ranges copy,Data.fields copy,maxDegree copy]
  have all (l : List Prog) : ∃ p, Polynomial p ∧ ∀ g ∈ l, ∀ x, (g.run x).mass ≤ p x.mass := by
    induction l with
    | nil => exact ⟨_,.var,by simp⟩
    | cons g l ih =>
      obtain ⟨p,a,k⟩ := ih
      refine ⟨_,g.poly.add a,?_⟩
      intro f h x
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right_of_le (f.bounded _).1
      · exact DL.add_left (k _ h x)
  obtain ⟨p,h,k⟩ := all gs
  refine ⟨p,h,?_⟩
  intro s m t b u
  have g : copy.run (input t b u)=input t b u := rfl
  refine ⟨k copy.left (by simp [gs]) (input t b u),?_,?_,?_,?_,?_⟩
  · rw [← keyList_eval g]; exact k _ (by simp [gs]) _
  · rw [← signList_eval g]; exact k _ (by simp [gs]) _
  · rw [← Data.ranges_eval g]; exact k _ (by simp [gs]) _
  · rw [← Data.fields_eval g]; exact k _ (by simp [gs]) _
  · have l := k (maxDegree copy) (by simp [gs]) (input t b u)
    rw [maxDegree_eval g,D.mass,Nat.add_comm] at l
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) l)

theorem mask_bound {A : Type} {f : A → D} {xs} {x} (h : x ∈ masks f xs) :
    x.mass ≤ (D.seq f xs).mass := by
  induction xs generalizing x with
  | nil => rw [masks,List.mem_singleton] at h; subst x; exact Nat.le_refl _
  | cons a xs ih =>
    rw [D.seq,D.mass]
    rcases List.mem_append.mp h with k|k
    · exact DL.add_left (ih k)
    obtain ⟨y,p,rfl⟩ := List.mem_map.mp k
    rw [D.mass]; exact Nat.add_le_add_left (ih p) _

variable (h : Fits t b u n)
include h

theorem Fits.mask {w} (e : w ∈ colours t b) : w.mass ≤ n :=
  Nat.le_trans (mask_bound e) h.keys

theorem Fits.edge {e} (k : e ∈ pairs s m) : (Code.edge e).mass ≤ 1+n+n := by
  obtain ⟨x,i,p⟩ := List.mem_flatMap.mp k
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp p
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans (mask_bound i) h.signs) _)
    (Nat.le_trans (mask_bound j) h.signs)

theorem Fits.colours : (colours t b).length ≤ 2^n := by
  rw [Certificate.colours,masks_size]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (D.seq_length ..) h.keys)

theorem Fits.pairs : (pairs s m).length ≤ 2^n * 2^n := by
  have l := Nat.le_trans (D.seq_length ..) h.signs
  rw [Certificate.signs,List.length_map] at l
  have v := Nat.pow_le_pow_right (by decide : 0<2) l
  exact Nat.le_trans (pairs_size ..) (Nat.mul_le_mul v v)

end ModalDL.Verifier
