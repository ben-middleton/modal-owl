import ModalDL.Circuit.Reduce

namespace ModalDL.Circuit
open Time DL

variable {I : Type} {x : I → Word} {a b : I → D}

namespace Fast

theorem reflD : Fast D.word D.word := refl _

theorem sizeD (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => bin (a i).list.length) := by
  have h : Fast x (fun i => (D.num (a i).list.length).word) := by
    apply l.reduce (nil x) (fun _ ys => .num ys.length) (fun _ _ s => .num (s.nat+1))
      (fun _ _ _ => rfl) (nil x) reflD.leftD.rightD.natD.inc.numeral .var
    intro e ys
    have := D.seq_length id ys
    have := Nat.log2_le_self ys.length
    simp only [D.mass,id_eq]; omega
  exact h.getNat

theorem sum (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (D.num (total D.nat (a i).list)).word) := by
  apply l.reduce (nil x) (fun _ ys => .num (total D.nat ys)) (fun _ t s => .num (t.nat+s.nat))
    (fun _ _ _ => rfl) (nil x)
    (reflD.rightD.natD.plus reflD.leftD.rightD.natD).numeral .var
  intro e ys
  have g := (D.seq id ys).sum_bound
  simp only [D.list_seq,List.map_id] at g
  simp only [D.mass,id_eq]; omega

theorem index (l : Fast x (fun i => (a i).word)) (key : Fast x (fun i => (b i).word)) :
    Fast x (fun i => bin ((a i).list.idxOf (b i))) := by
  have h : Fast x (fun i => (D.num ((a i).list.idxOf (b i))).word) := by
    apply l.reduce key (fun e ys => .num (ys.idxOf e))
      (fun e t s => if t=e then .num 0 else .num (s.nat+1))
      _ (nil x) ((reflD.rightD.eqD reflD.leftD.leftD).ifD (nil _) reflD.leftD.rightD.natD.inc.numeral)
      .var
    · intro e ys
      have := D.seq_length id ys
      have := D.idx_le ys e
      have := Nat.log2_le_self (ys.idxOf e)
      simp only [D.mass,id_eq]; omega
    · intro e t ys
      simp [List.idxOf_cons,cond_eq_if]; split <;> rfl
  exact h.getNat

theorem member (l : Fast x (fun i => (a i).word)) (key : Fast x (fun i => (b i).word)) :
    Fast x (signal fun i => decide (b i∈(a i).list)) := by
  apply ((l.index key).eqNat l.sizeD).not.congr
  intro i
  by_cases h : b i ∈ (a i).list
  · simp [signal,h,Nat.ne_of_lt (List.idxOf_lt_length h)]
  · simp [signal,h,List.idxOf_eq_length h]

theorem unique (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (D.seq id (distinct (a i).list)).word) := by
  apply l.reduce (nil x) (fun _ ys => D.seq id (distinct ys))
    (fun _ t s => if t∈s.list then s else .pair t s) _ (nil x)
    ((reflD.leftD.rightD.member reflD.rightD).ifD reflD.leftD.rightD
      (reflD.rightD.fork reflD.leftD.rightD)) .var
  · intro e ys
    have := D.distinct_bound ys
    simp only [id_eq]; omega
  · intro e t ys
    dsimp only
    rw [distinct]
    by_cases h : t ∈ ys <;> simp [h,D.seq]

theorem chain (l : Fast x (fun i => (a i).word)) (v : Fast x (fun i => (b i).word)) :
    Fast x (fun i => (D.chain (b i).left (b i).right (a i).list).word) := by
  apply l.reduce v (fun e => D.chain e.left e.right)
    (fun e => D.node e.left) (fun _ _ _ => rfl) v.rightD
    (reflD.leftD.leftD.leftD.fork (reflD.rightD.fork reflD.leftD.rightD))
    (.add .var (.mul .var (.add (.const 2) .var)))
  intro e ys
  have := e.right_le
  have := Nat.mul_le_mul (D.seq_length id ys)
    (Nat.add_le_add_left e.left_le 2)
  have te : total D.mass ys = total (fun x : D => x.mass) ys := rfl
  rw [D.chain_size,te]
  simp only [D.seq_mass,id_eq] at *
  have := Nat.mul_le_mul (show 1+ys.length+total (fun x : D => x.mass) ys ≤
      1+e.mass+(1+ys.length+total (fun x : D => x.mass) ys) by omega)
    (show 2+e.mass ≤ 2+(1+e.mass+(1+ys.length+total (fun x : D => x.mass) ys)) by omega)
  omega

theorem execute {f : D → D} (h : computes f) (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (f (a i)).word) := h.apply g

theorem each (l : Fast x (fun i => (a i).word)) (v : Fast x (fun i => (b i).word))
    (f : Prog) (h : computes f.run) :
    Fast x (fun i => (D.seq (fun t => f.run (.pair (b i) t)) (a i).list).word) := by
  apply l.reduce v (fun e => D.seq (fun t => f.run (.pair e t)))
    (fun e t s => D.pair (f.run (.pair e t)) s) (fun _ _ _ => rfl) (nil x)
    ((h.apply (reflD.leftD.leftD.fork reflD.rightD)).fork reflD.leftD.rightD)
    (.add (.add (.const 1) .var) (.mul .var f.poly))
  intro e ys
  apply D.seq_bound
  · have := D.seq_length id ys; simp only [id_eq]; omega
  · intro t g
    apply Nat.le_trans (f.bounded _).1
    apply f.poly.mono
    rw [D.mass]
    exact Nat.add_le_add_left (D.seq_member id g) _

end Fast
end ModalDL.Circuit
