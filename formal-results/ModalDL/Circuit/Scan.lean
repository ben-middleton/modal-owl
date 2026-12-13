import ModalDL.Circuit.Trees

/-! Scans run once per cons cell. The caller proves a polynomial space
invariant for the accumulator at every prefix of the input list. -/
namespace ModalDL.Circuit
open Time DL

def computes (f : D → D) := Fast D.word (fun v => (f v).word)

variable {I : Type} {x : I → Word} {a b : I → D} {f : D → D}

theorem computes.apply (h : computes f) (g : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (f (a i)).word) :=
  g.trans (Fast.pre h a)

namespace Scan

variable (op : D → D → D)
def code (v : D × D) := pair v.1.word v.2.word
def step (v : D × D) :=
  if shape v.1 then true::code (v.1.right,op v.2 v.1.left)
  else false::v.2.word

theorem body (h : computes (fun v => op v.left v.right)) : Fast code (step op) := by
  have l : Fast code (fun i => i.1.word) := Fast.first
  have r : Fast code (fun i => i.2.word) := Fast.second
  exact l.isPair.cond ((l.rightD.pair (h.apply (r.fork l.leftD))).cons true) (r.cons false)

theorem path (l z : D) (m : Nat)
    (h : ∀ ys zs, l.list=ys++zs → (ys.foldl op z).mass ≤ m) :
    Chain code (step op) (8*l.mass+1+4*m) (true::code (l,z)) (l.list.length+1)
      (false::(l.list.foldl op z).word) := by
  have len : (code (l,z)).length ≤ 8*l.mass+1+4*m := by
    have a : z.mass ≤ m := h [] l.list rfl
    have := z.word_size
    have := l.word_size
    simp only [code,pair_length]; omega
  induction l generalizing z with
  | num n => exact .next (D.num n,z) len (.refl _)
  | pair t s _ ih =>
    apply Chain.next (D.pair t s,z) len
    have g : ∀ ys zs, s.list=ys++zs → (ys.foldl op (op z t)).mass ≤ m :=
      fun ys zs k => h (t::ys) zs (by simp [D.list,k])
    exact (ih _ g (by
      have := (op z t).word_size
      have := s.word_size
      have a : (op z t).mass ≤ m := g [] s.list rfl
      simp only [code,pair_length]; omega)).mono (by simp only [D.mass]; omega)

end Scan

theorem Fast.massBound (h : Fast x (fun i => (a i).word)) :
    ∃ p, Polynomial p ∧ ∀ i, (a i).mass ≤ p (x i).length := by
  obtain ⟨p,g,r⟩ := h.growth
  exact ⟨p,g,fun i => Nat.le_trans (mass_word _) (r i)⟩

theorem Fast.scan (l : Fast x (fun i => (a i).word)) (z : Fast x (fun i => (b i).word))
    (op : D → D → D) (step : computes (fun v => op v.left v.right))
    {p} (hp : Polynomial p) (g : ∀ i ys zs, (a i).list=ys++zs →
      (ys.foldl op (b i)).mass ≤ p (x i).length) :
    Fast x (fun i => ((a i).list.foldl op (b i)).word) := by
  obtain ⟨u,h,k⟩ := l.massBound
  apply Fast.loop ((l.pair z).cons true) (Scan.body op step) (h.add (.const 1))
    (.add (.add (.mul (.const 8) h) (.const 1)) (.mul (.const 4) hp))
  intro i
  refine ⟨_, Nat.succ_le_succ (Nat.le_trans (a i).length_le (k i)),
    (Scan.path op _ _ _ (g i)).mono ?_⟩
  have := k i; omega

theorem seq_fold (xs : List D) : xs.foldr D.pair (.num 0) = D.seq id xs := by
  induction xs <;> simp [D.seq, *]

theorem length_rev (xs : List D) :
    (D.seq id xs.reverse).mass = (D.seq id xs).mass := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons]
    have e := D.seq_append id xs.reverse [x]
    rw [ih] at e
    simp only [D.seq,D.mass,id_eq,Nat.log2_zero] at e ⊢
    omega

theorem Fast.revD (l : Fast x (fun i => (a i).word)) :
    Fast x (fun i => (D.seq id (a i).list.reverse).word) := by
  obtain ⟨p,h,k⟩ := l.massBound
  have t : computes (fun v => D.pair v.right v.left) :=
    (Fast.refl D.word).rightD.fork (Fast.refl D.word).leftD
  have e (ys : List D) : ys.foldl (fun s t => D.pair t s) (.num 0)=D.seq id ys.reverse := by
    rw [← seq_fold,List.foldr_reverse]
  refine (l.scan (b:=fun _ => D.num 0) (Fast.const _ _) (fun s t => D.pair t s) t h ?_).congr
    fun i => congrArg D.word (e _)
  intro i ys zs hz
  rw [e,length_rev]
  have := D.seq_append id ys zs
  have := (D.seq id zs).pos
  have u := Nat.le_trans (a i).normalize (k i)
  rw [hz] at u; omega

end ModalDL.Circuit
