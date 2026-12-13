import ModalDL.Certificate.Active

namespace ModalDL.Certificate
open DL Roles Target Time Graph Balance
variable {A B : Type} {s : Sig} {m : Nat}

theorem through {p : A → Prop} {q : B → Prop} (k) {xs : List A} {ys : List B}
    (n : xs.Nodup) (e : xs.length=ys.length)
    (f : ∀ (i : Nat) hx hy, p (xs[i]'hx) ↔ q (ys[i]'hy)) :
    Count k (fun x => x ∈ xs ∧ p x) ↔ k ≤ takeCount ys q := by
  rw [counts n]
  suffices takeCount xs p=takeCount ys q by rw [this]
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | simp at e
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      have t := ih (List.nodup_cons.mp n).2 (Nat.succ.inj e)
        (fun i h k => f (i+1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ k))
      have h : p x ↔ q y := f 0 (by simp) (by simp)
      by_cases b : p x
      · simpa [takeCount,Balance.choose,b,h.mp b] using t
      · simpa [takeCount,Balance.choose,b,mt h.mpr b] using t

theorem index_count (xs : List A) (p : A → Prop) (k) :
    Count k (fun i => p (xs.get i)) ↔ k ≤ takeCount xs p := by
  have h := through (p:=fun i => p (xs.get i)) (q:=p) k (range_nodup xs.length)
    (ys:=xs) (List.length_finRange) (by intro i w q; simp)
  simpa only [fin_mem,true_and] using h

namespace Scene
variable {t : Theory s m} {b : Bank (Node s m)} {d : DataMap} (l : Scene t b d)

def visited (x : l.X) := x :: l.wire.next x

theorem nodup (x) : (l.visited x).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨i,_,k⟩ := List.mem_map.mp h
    exact l.wire.different x i k
  · exact List.pairwise_map.mpr ((range_nodup _).imp
      (fun n e => n (l.wire.separate x _ _ e)))

def qualifies (r : Target.Op s m) (c : C s m) (v : Bool) (x y) :=
  l.base (norm r) x y ∧ (holds (l.u y) c ↔ v=true)

theorem count (r : Target.Op s m) (c : C s m) (v x k) :
    Count k (fun y => y ∈ l.visited x ∧ l.qualifies r c v x y) ↔
      k ≤ takeCount (row (l.v x)) (query r c v) := by
  apply through k (l.nodup x) (by simp [visited,row,Wiring.next])
  intro i hx hy
  cases i with
  | zero => exact and_congr (explicit (l.self x) _) Iff.rfl
  | succ i =>
    have a : i < (l.v x).list.length := Nat.lt_of_succ_lt_succ hy
    simp only [visited,Wiring.next,List.getElem_cons_succ,List.getElem_map,
      List.getElem_finRange,row]
    let j : (l.v x).Pos := ⟨i,a⟩
    change l.qualifies r c v x (l.dest x j) ↔ query r c v ((l.v x).get j)
    rw [qualifies,l.colour,explicit (l.arc x j)]
    rfl

theorem witness {r : Target.Op s m} {c : C s m} {v x}
    (h : 1 ≤ takeCount (row (l.v x)) (query r c v)) :
    ∃ y, l.qualifies r c v x y := by
  obtain ⟨y,_,p⟩ := (one_count _).mp ((l.count ..).mpr h)
  exact ⟨_,p⟩

theorem covers {S : Node s m → Prop} (g : Admissible t S) {r c x y k}
    (i : C.ge k r c ∈ terms t) (h : ¬holds (l.u x) (.ge k r c))
    (j : l.base (norm r) x y) (p : holds (l.u y) c) : y ∈ l.visited x := by
  rcases j with top|⟨e,⟨rfl,_⟩|⟨q,rfl,_⟩|⟨q,rfl,z⟩,a⟩
  · exact (g.top (top ▸ (safe_term g i).1)).elim
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (l.wire.mem_next _ _)
  by_cases u : (l.v y).shared q
  · obtain ⟨m,v,_⟩ := l.wire.paired y q u
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,fin_mem _,v⟩)
  apply False.elim
  apply h
  have eq : e=marked ((l.v y).link q) := congrArg marked z.symm
  rw [eq] at a
  rw [l.colour]
  exact (l.good y q).counted u _ i a p

theorem ge_iff {S : Node s m → Prop} (g : Admissible t S) {r c k} (x)
    (i : C.ge k r c ∈ terms t) :
    holds (l.u x) (.ge k r c) ↔ Count k (fun y => l.base (norm r) x y ∧ holds (l.u y) c) := by
  have e : holds (l.u x) (.ge k r c) ↔ k ≤ takeCount (row (l.v x)) (query r c true) :=
    (l.ok x).concepts _ i
  rw [← l.count] at e
  simp only [qualifies,iff_true] at e
  refine ⟨fun u => count_mono (fun _ => And.right) (e.mp u),?_⟩
  exact fun h => Classical.byContradiction fun b => b (e.mpr (count_mono
    (fun _ p => ⟨l.covers g i b p.1 p.2,p⟩) h))

end Scene
end ModalDL.Certificate
