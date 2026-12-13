import ModalDL.Time.Total

/-! Parallel oracle programs and polynomial metric reductions.
A preprocessor computes a finite list without access to any oracle bit.
One postprocessor receives the original input and the full bit vector. -/
namespace ModalDL.Time
open DL Decision Prog

noncomputable def bit (p : Prop) : D := by
  classical
  exact if p then .num 1 else .num 0

@[simp] theorem bit_yes {p} (h : p) : bit p = .num 1 := by simp [bit,h]
@[simp] theorem bit_no {p} (h : ¬p) : bit p = .num 0 := by simp [bit,h]

def flip := tests copy 1 (num 0) (num 1)
theorem flip_bit {p q} (e : p ↔ ¬q) : flip.run (bit p) = bit q := by
  by_cases h : q <;> simp [flip,bit,e,h]

noncomputable def replies (L : D → Prop) (queries : D) :=
  D.seq (fun x => bit (L x)) queries.list

structure FunctionProblem where
  Input : Type u
  code : Input → D
  legal : Input → Prop
  output : Input → D

namespace FunctionProblem
variable {l : Level} {P : FunctionProblem.{u}} {Q : FunctionProblem.{v}}

def total (f : D → D) : FunctionProblem := ⟨D,id,fun _ => True,f⟩

def computes (P : FunctionProblem) (pre post : Prog) (L : D → Prop) :=
  ∀ x, P.legal x →
    post.run (.pair (P.code x) (replies L (pre.run (P.code x)))) = P.output x

def Parallel (l : Level) (P : FunctionProblem) :=
  ∃ L pre post, Member l (language L) ∧ P.computes pre post L

def Metric (P Q : FunctionProblem) :=
  ∃ pre post : Prog, ∀ x, P.legal x → ∃ y, Q.legal y ∧ pre.run (P.code x) = Q.code y ∧
    post.run (.pair (P.code x) (Q.output y)) = P.output x

def ParallelHard (l : Level) (Q : FunctionProblem) :=
  ∀ f : D → D, Parallel l (total f) → (total f).Metric Q

def ParallelComplete (l : Level) (P : FunctionProblem) :=
  Parallel l P ∧ ParallelHard l P

theorem Parallel.pull (g : Parallel l Q) (metric : P.Metric Q) : Parallel l P := by
  obtain ⟨L,a,b,u,h⟩ := g
  obtain ⟨p,q,t⟩ := metric
  let post := after q (both copy.left (after b (both (after p copy.left) copy.right)))
  refine ⟨L,after a p,post,u,?_⟩
  intro x hx
  obtain ⟨y,hy,eq,out⟩ := t x hx
  simp only [post,run_after,run_both,run_left,run_copy,D.fst,run_right,D.snd,eq,h y hy,out]

theorem reply_length (L : D → Prop) (x) :
    (replies L x).list.length = x.list.length := by simp [replies]

theorem replies_mass (L : D → Prop) (x) :
    (replies L x).mass ≤ 1+x.mass+x.mass*2 := by
  refine D.seq_bound _ x.length_le ?_
  intro i _
  by_cases h : L i
  · rw [bit_yes h,D.mass]; have := Nat.log2_le_self 1; omega
  · rw [bit_no h,D.zero]; decide

theorem Parallel.cost (g : Parallel l P) :
    ∃ L pre post, Member l (language L) ∧ P.computes pre post L ∧
      ∃ p, Polynomial p ∧ ∀ x, P.legal x →
        let a := P.code x
        let qs := pre.run a
        let r := replies L qs
        qs.list.length ≤ p a.mass ∧ qs.mass ≤ p a.mass ∧
        pre.time a + post.time (.pair a r) ≤ p a.mass := by
  obtain ⟨L,f,g,h,e⟩ := g
  let q := fun n => 1+n+(1+f.bound n+f.bound n*2)
  have hq : Polynomial q := .add (.add (.const _) .var)
    (.add (.add (.const _) f.poly) (.mul f.poly (.const _)))
  refine ⟨L,f,g,h,e,_,f.poly.add (g.poly.comp hq),?_⟩
  intro x _
  let a := P.code x
  let r := replies L (f.run a)
  have l := (f.bounded a).1
  have u : (D.pair a r).mass ≤ q a.mass := by
    have t : r.mass ≤ _ := replies_mass L (f.run a)
    rw [D.mass]; unfold q; omega
  exact ⟨Nat.le_add_right_of_le (Nat.le_trans (f.run a).length_le l),
    Nat.le_add_right_of_le l,Nat.add_le_add (f.bounded _).2
      (Nat.le_trans (g.bounded _).2 (g.poly.mono u))⟩

end FunctionProblem
end ModalDL.Time
