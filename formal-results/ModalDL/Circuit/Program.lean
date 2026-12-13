import ModalDL.Circuit.Walk

namespace ModalDL.Circuit
open Time
namespace Walk

theorem path (f : D → D) (n : Nat) (e t w s : D) (u : e.mass+t.mass ≤ n) :
    ∃ k, k ≤ t.mass ∧ Chain D.word (step f) (room n t w s)
      (true::(request e t w s).word) k (true::(push e w (.pair (sweep f e t) s)).word) := by
  induction t using sweep.induct f e generalizing w s with
  | case1 h x y ih jh =>
    let t := D.node h x y
    let a := sweep f e x
    let b := sweep f e y
    let v := D.pair (done t) w
    have m : t.mass=1+h.mass+(1+x.mass+y.mass) := rfl
    change e.mass+t.mass ≤ n at u
    have l : e.mass+x.mass ≤ n := by omega
    have r : e.mass+y.mass ≤ n := by omega
    obtain ⟨k,hk,z⟩ := ih (.pair (visit y) v) s l
    obtain ⟨j,hj,q⟩ := jh v (.pair a s) r
    obtain ⟨p₁,p₂,p₃⟩ := portions n e h x y w s a b u
      (sweep_space f e n x l) (sweep_space f e n y r)
    have enter : Chain D.word (step f) (room n t w s) (true::(request e t w s).word) 1
        (true::(request e x (.pair (visit y) v) s).word) :=
      .next (request e t w s) (start _ _ _ _ _ u) (.refl _)
    have leave : Chain D.word (step f) (room n t w s)
        (true::(push e v (.pair b (.pair a s))).word) 1
        (true::(push e w (.pair (sweep f e t) s)).word) := by
      refine .next (push e v (.pair b (.pair a s))) p₃ ?_
      unfold t
      rw [D.node,sweep]
      exact .refl _
    refine ⟨1+k+j+1,?_,((enter.trans (z.mono p₁)).trans (q.mono p₂)).trans leave⟩
    change _ ≤ t.mass; omega
  | case2 t no =>
    have p : shape t.right=false := by
      cases t with
      | num => rfl
      | pair h v => cases v with
        | num => rfl
        | pair => exact False.elim (no _ _ _ rfl)
    refine ⟨1,t.pos,?_⟩
    rw [sweep]
    exact on_leaf f n e t w s u p
    exact no

theorem correct {f : D → D} (h : computes f) :
    computes (fun x => sweep f x.left x.right) := by
  have zero := Fast.nil D.word
  have env := Fast.reflD.leftD
  have t := Fast.reflD.rightD
  have init := env.fork (((zero.fork t).fork zero).fork zero)
  have pol : Polynomial rate := .add (.const _) (.mul (.const _) .var)
  let size (n : Nat) := 4*(5+2*n+n*rate (2*n))
  have bound : Polynomial size := .mul (.const _) (.add (.add (.const _) (.mul (.const _) .var))
      (.mul .var (pol.comp (.mul (.const _) .var))))
  apply Fast.loop (init.cons true) (body h) (.add .var (.const 1)) bound
  intro i
  have w := mass_word i
  have a := i.left_le
  have b := i.right_le
  let n := 2*i.word.length
  have u : i.left.mass+i.right.mass ≤ n := by unfold n; omega
  obtain ⟨k,g,z⟩ := path f n _ _ (.num 0) (.num 0) u
  let s := D.pair (sweep f i.left i.right) (.num 0)
  have l : room n i.right (.num 0) (.num 0) ≤ size i.word.length := by
    have := Nat.mul_le_mul_right (rate n) (Nat.le_trans b w)
    simp only [room,size,D.zero]; unfold n at *; omega
  have r : (push i.left (.num 0) s).word.length ≤ size i.word.length := by
    apply Nat.le_trans (D.word_size _)
    have c := sweep_space f i.left n i.right u
    have d := Nat.mul_le_mul (Nat.le_trans b w) (show 1+128*n≤rate n by unfold rate; omega)
    simp only [push,D.node,s,D.mass,Nat.log2_zero,size]
    unfold n at c d u; omega
  refine ⟨k+1,Nat.succ_le_succ (Nat.le_trans g (Nat.le_trans b w)),
    (z.mono l).trans (.next (push i.left (.num 0) s) r (.refl _))⟩
end Walk

/-- Every program in the certificate, reduction and query language has
a uniform polynomial-time realization by a finite three-stack controller. -/
theorem program (p : Prog) : computes p.run := by
  induction p with
  | copy => exact Fast.reflD
  | lit d => exact Fast.constantD _ d
  | prim o => exact primitive o
  | both _ _ a b => exact Fast.fork a b
  | after _ _ a b => exact a.apply b
  | test _ _ _ _ a b h k => exact (Fast.eqD a b).ifD h k
  | each f h => exact Fast.reflD.rightD.each Fast.reflD.leftD f h
  | fold f h => exact Walk.correct h
  | loop f h => exact Repeat.correct h

end ModalDL.Circuit
