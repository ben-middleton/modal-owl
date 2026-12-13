import ModalDL.Circuit.Engine

namespace ModalDL.Circuit
open Time Stack Controller

def Action.apply (i : Action) (s : D) : D :=
  match i with
  | .zero => .pair (.num 0) s
  | .digit b => .pair (.num (2*s.left.nat+val b)) s.right
  | .combine => .pair (.pair s.left s.right.left) s.right.right

def store (x s : D) : Tapes := (pack (D.pair x s).word [],[],[])
def answer (v : Prog) (x s : D) : Bool := decide (v.run (.pair x s.left)=.num 1)
def result (v : Prog) (x s : D) : Tapes := (pack [answer v x s] [],[],[])

def source (x s : D) : Mode → Tapes
  | .start => Engine.raw x.word
  | _ => store x s

def target (v : Prog) (x s : D) : Mode → Tapes
  | .start => store x (.num 0)
  | .build a => store x (a.apply s)
  | .test => result v x s

def initial := seq save (seq (push none) back)

theorem initial_run (w : Word) :
    initial.Run (Engine.raw w) (4*w.length+6) (pack w [],[],[]) := by
  have m (b : Tape) : (loop active saveStep).Run (w.map some,b,[]) (2*w.length+1)
      ([],bits w.reverse b,[]) := by
    induction w generalizing b with
    | nil => exact stop _ rfl
    | cons i u ih =>
      simp only [List.reverse_cons,bits_append,bits_cons,bits_nil,List.length_cons,List.map_cons]
      rw [show 2*(u.length+1)+1=1+(2*u.length+1)+1 by omega]
      exact again rfl (act _ _) (ih (some i::b))
  have a : save.Run (Engine.raw w) (2*w.length+3) ([],pack w.reverse [],[]) := by
    rw [show 2*w.length+3=1+(2*w.length+1+1) by omega]
    exact (change_run ..).thenDo ((m _).thenDo (change_run ..))
  have b := back_run w.reverse [none] [] []
  rw [List.length_reverse,List.reverse_reverse] at b
  rw [show 4*w.length+6=(2*w.length+3)+(1+(2*w.length+2)) by omega]
  exact a.thenDo ((push_run ..).thenDo b)

theorem action_fast (a : Action) : computes (Action.apply a) := by
  have g := Fast.reflD
  cases a with
  | zero => exact (Fast.nil _).fork g
  | digit b =>
    have l := g.leftD.natD.double
    exact (l.plus (b:=fun _ => val b) (Fast.const _ _)).numeral.fork g.rightD
  | combine => exact (g.leftD.fork g.rightD.leftD).fork g.rightD.rightD

def Realizes (v : Prog) (i : Mode) (c : Controller) (p : Nat → Nat) :=
  ∀ x s, ∃ n, n ≤ p (1+x.mass+s.mass) ∧ c.Run (source x s i) n (target v x s i)

def cost (p : Nat → Nat) (n : Nat) := 16*n+6+p (4*n)

theorem cost_poly {p} (h : Polynomial p) : Polynomial (cost p) :=
  .add (.add (.mul (.const 16) .var) (.const 6)) (h.comp (.mul (.const 4) .var))

theorem realization (v : Prog) (i : Mode) :
    ∃ c p, Polynomial p ∧ Realizes v i c p := by
  cases i with
  | start =>
    obtain ⟨c,p,h,k⟩ := Fast.reflD.fork (Fast.nil _)
    refine ⟨initial.seq c,_,cost_poly h,fun x s => ?_⟩
    obtain ⟨n,l,r⟩ := k x
    refine ⟨_,?_,(initial_run _).thenDo (r [] [] [])⟩
    have := x.word_size
    have := h.mono (show x.word.length ≤ 4*(1+x.mass+s.mass) by omega)
    unfold cost; omega
  | build a =>
    obtain ⟨c,p,h,k⟩ := Fast.reflD.leftD.fork ((action_fast a).apply Fast.reflD.rightD)
    refine ⟨c,_,cost_poly h,fun x s => ?_⟩
    obtain ⟨n,l,r⟩ := k (.pair x s)
    refine ⟨n,?_,r [] [] []⟩
    have e := Nat.le_trans l (h.mono (D.word_size _))
    rw [D.mass] at e; unfold cost; omega
  | test =>
    obtain ⟨c,p,h,k⟩ := ((program v).apply (Fast.reflD.leftD.fork Fast.reflD.rightD.leftD)).eqD
      (Fast.constantD _ (.num 1))
    refine ⟨c,_,cost_poly h,fun x s => ?_⟩
    obtain ⟨n,l,r⟩ := k (.pair x s)
    refine ⟨n,?_,r [] [] []⟩
    have e := Nat.le_trans l (h.mono (D.word_size _))
    rw [D.mass] at e; unfold cost; omega

theorem uniform {A : Type} [Finite A] (p : A → Nat → Nat) (h : ∀ a, Polynomial (p a)) :
    ∃ q, Polynomial q ∧ ∀ a x, p a x ≤ q x := by
  have aux (xs : List A) : ∃ q, Polynomial q ∧ ∀ a ∈ xs, ∀ x, p a x ≤ q x := by
    induction xs with
    | nil => exact ⟨_,.const 0,by simp⟩
    | cons a l ih =>
      obtain ⟨q,k,g⟩ := ih
      refine ⟨_,(h a).add k,?_⟩
      intro b hb x
      rcases List.mem_cons.mp hb with rfl|r
      · exact Nat.le_add_right ..
      · exact Nat.le_trans (g b r x) (Nat.le_add_left ..)
  obtain ⟨q,k,g⟩ := aux (Finite.all A)
  exact ⟨q,k,fun a => g a (Finite.mem a)⟩

theorem driver (v : Prog) : ∃ (c : Engine) (p : Nat → Nat), Polynomial p ∧ ∀ i, Realizes v i (c i) p := by
  have e (i) := realization v i
  let c (i) := (e i).choose
  let p (i) := (e i).choose_spec.choose
  have k (i) : Polynomial (p i) ∧ Realizes v i (c i) (p i) := (e i).choose_spec.choose_spec
  obtain ⟨q,g,b⟩ := uniform p (fun i => (k i).1)
  refine ⟨c,q,g,fun i x s => ?_⟩
  obtain ⟨n,u,r⟩ := (k i).2 x s
  exact ⟨n,Nat.le_trans u (b _ _),r⟩

end ModalDL.Circuit
