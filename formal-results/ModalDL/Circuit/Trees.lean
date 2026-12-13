import ModalDL.Circuit.Read
import ModalDL.Time.Program

namespace ModalDL.Circuit
open Time

def shape : D → Bool | .num _ => false | .pair .. => true

variable {I J K : Type} {x y : I → Word} {a b : I → D} {n : I → Nat}

namespace Fast

theorem digits (g : Fast x (fun i => bin (n i))) : Fast x (fun i => D.digits (n i)) := by
  apply (g.zero.cond (const _ (D.digits 0)) g).congr
  intro i; by_cases h : n i=0 <;> simp [h,bin]

theorem numeral (g : Fast x (fun i => bin (n i))) :
    Fast x (fun i => (D.num (n i)).word) :=
  ((g.digits.pair (const _ [])).cons false).congr fun i => by simp [D.word,Circuit.pair]

theorem eqD (g : Fast x (fun i => (a i).word)) (h : Fast x (fun i => (b i).word)) :
    Fast x (signal fun i => decide (a i=b i)) := by
  apply (g.eq h).congr
  intro i; simp only [signal,List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  exact ⟨D.word_inj,congrArg _⟩

theorem isPair (g : Fast x (fun i => (a i).word)) :
    Fast x (signal fun i => shape (a i)) :=
  g.head.congr fun i => by cases e : a i <;> simp [signal,e,D.word,shape]

theorem casesD (g : Fast x (fun i => (a i).word))
    (num : J → I) (fork : K → I)
    (e : ∀ i n, a i=.num n → ∃ j, num j=i)
    (f : ∀ i u v, a i=.pair u v → ∃ j, fork j=i)
    (l : Fast (fun j => x (num j)) (fun j => y (num j)))
    (r : Fast (fun j => x (fork j)) (fun j => y (fork j))) : Fast x y := by
  apply g.isPair.branch fork num
  · intro i h; cases w : a i with
    | num => simp [w,shape] at h
    | pair => exact f i _ _ w
  · intro i h; cases w : a i with
    | num => exact e i _ w
    | pair => simp [w,shape] at h
  exact r
  exact l

theorem fork (g : Fast x (fun i => (a i).word)) (h : Fast x (fun i => (b i).word)) :
    Fast x (fun i => (D.pair (a i) (b i)).word) :=
  (g.append h).cons true

theorem getLeft (g : Fast x (fun i => (D.pair (a i) (b i)).word)) :
    Fast x (fun i => (a i).word) := by
  have e : Fast x (fun i => true::((a i).word++(b i).word)) := g
  have r : Fast x (fun i => Circuit.pair (Circuit.pair (a i).word (b i).word)
      (unary (a i).mass)) := e.uncons.readD
  exact r.left.left

theorem getRight (g : Fast x (fun i => (D.pair (a i) (b i)).word)) :
    Fast x (fun i => (b i).word) := by
  have e : Fast x (fun i => true::((a i).word++(b i).word)) := g
  have r : Fast x (fun i => Circuit.pair (Circuit.pair (a i).word (b i).word)
      (unary (a i).mass)) := e.uncons.readD
  exact r.left.right

theorem mass (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => unary (a i).mass) := by
  have p : Fast x (fun i => (a i).word++[]) := g.congr fun i => by simp
  have r : Fast x (fun i => Circuit.pair (Circuit.pair (a i).word []) (unary (a i).mass)) :=
    p.readD
  exact r.right

theorem getNat (g : Fast x (fun i => (D.num (n i)).word)) : Fast x (fun i => bin (n i)) := by
  have h : Fast x (fun i => false::Circuit.pair (D.digits (n i)) []) :=
    g.congr fun i => by simp [D.word,Circuit.pair]
  have t := g.eqD (b:=fun _ => D.num 0) (const _ _)
  apply (t.cond (const _ []) h.uncons.left).congr
  intro i; simp [bin]

theorem casesTree {y : D → Word} (g : Fast (fun i => (D.num i).word) (fun i => y (.num i)))
    (h : Fast (fun i : D × D => (D.pair i.1 i.2).word) (fun i => y (.pair i.1 i.2))) :
    Fast D.word y :=
  (refl D.word).casesD D.num (fun i : D × D => D.pair i.1 i.2)
    (fun _ n e => ⟨n,e.symm⟩) (fun _ u v e => ⟨(u,v),e.symm⟩) g h

theorem leftD (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (a i).left.word) := by
  have l : Fast D.word (fun v => v.left.word) :=
    casesTree (const _ (D.num 0).word) ((refl _).getLeft)
  exact g.trans (l.pre a)

theorem rightD (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (a i).right.word) := by
  have l : Fast D.word (fun v => v.right.word) :=
    casesTree (const _ (D.num 0).word) ((refl _).getRight)
  exact g.trans (l.pre a)

theorem natD (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => bin (a i).nat) := by
  have l : Fast D.word (fun v => bin v.nat) :=
    casesTree ((refl _).getNat) (const _ (bin 0))
  exact g.trans (l.pre a)

theorem ifD {p : I → Prop} [DecidablePred p] (h : Fast x (signal fun i => decide (p i)))
    (u : Fast x (fun i => (a i).word)) (v : Fast x (fun i => (b i).word)) :
    Fast x (fun i => (if p i then a i else b i).word) :=
  (h.cond u v).congr fun i => by simp only [decide_eq_true_eq]; split <;> rfl

theorem value (g : Fast x (signal fun i => shape (a i))) :
    Fast x (fun i => (Op.shape.run (a i)).word) :=
  (g.cond (const _ (D.num 1).word) (const _ (D.num 0).word)).congr fun i =>
    by cases a i <;> rfl

end Fast
end ModalDL.Circuit
