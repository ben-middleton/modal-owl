import ModalDL.Circuit.Primitive

namespace ModalDL.Circuit
open Time

theorem Fast.fit {I : Type} {x : I → Word} {a : I → D} {n : I → Nat}
    (l : Fast x (fun i => (a i).word)) (p : Fast x (fun i => bin (n i))) :
    Fast x (fun i => (Time.fit (n i) (a i)).word) :=
  (l.mass.fromUnary.le p).ifD l (nil _)

namespace Repeat

structure State where
  k : Nat
  space : Nat
  a : D

def code (s : State) := pair (unary s.k) (pair (unary s.space) s.a.word)
def next (f : D → D) (s : State) : State :=
  ⟨s.k-1,s.space,fit s.space (f s.a)⟩

def step (f : D → D) (s : State) :=
  if !(unary s.k).isEmpty then true::code (next f s)
  else false::s.a.word

variable {f : D → D}

theorem body (h : computes f) : Fast code (step f) := by
  have k : Fast code (fun i => unary i.k) := Fast.first
  have r : Fast code (fun i => pair (unary i.space) i.a.word) := Fast.second
  have p : Fast code (fun i => unary i.space) := r.left
  have a : Fast code (fun i => i.a.word) := r.right
  have d : Fast code (fun i => unary (i.k-1)) :=
    k.tail.congr fun i => by cases i.k <;> simp [unary,List.replicate_succ]
  exact k.isCons.cond ((d.pair (p.pair ((h.apply a).fit p.fromUnary))).cons true) (a.cons false)

theorem path (f : D → D) (k n : Nat) (a : D) (l : k≤n) (r : a.mass≤n) :
    Chain code (step f) (8*n+2) (true::code ⟨k,n,a⟩) (k+1)
      (false::(iterate f n k a).word) := by
  induction k generalizing a with
  | zero =>
    refine .next (State.mk 0 n a) ?_ (.refl _)
    have := a.word_size
    simp only [code,pair_length,unary_length]; omega
  | succ k ih =>
    refine .next (State.mk (k+1) n a) ?_ ?_
    · have := a.word_size
      simp only [code,pair_length,unary_length]; omega
    simp only [step,unary_succ,List.isEmpty_cons,Bool.not_false,if_true,next,Nat.add_sub_cancel,iterate]
    exact ih _ (by omega) (fit_bound _ _ (by omega))

theorem correct (h : computes f) :
    computes (fun v => iterate f v.mass v.left.list.length v.right) := by
  have g := Fast.reflD
  have l : Fast D.word (fun x => unary x.left.list.length) := by
    apply (g.leftD.sizeD.clip g.mass).congr
    intro i; rw [Nat.min_eq_left (Nat.le_trans i.left.length_le i.left_le)]
  apply Fast.loop ((l.pair (g.mass.pair g.rightD)).cons true)
    (body h) (.add .var (.const 1)) (.add (.mul (.const 8) .var) (.const 2))
  intro i
  have a := Nat.le_trans i.left.length_le i.left_le
  have b := mass_word i
  refine ⟨_,Nat.succ_le_succ (Nat.le_trans a b),(path f _ _ _ a i.right_le).mono ?_⟩
  simp only [id_eq]; omega

end Repeat

end ModalDL.Circuit
