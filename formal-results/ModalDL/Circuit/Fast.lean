import ModalDL.Circuit.Pair

/-! Uniform polynomial time computation on encoded inputs. The type
index specifies the valid inputs. The controller cannot access it. -/
namespace ModalDL.Circuit
open Stack Controller
variable {I J : Type} {a b c d : Word} {m n : Nat} {p q : Controller}

def Acts (p : Controller) (a : Word) (n : Nat) (b : Word) :=
  ∀ t u v, p.Run (pack a t,u,v) n (pack b t,u,v)

def Under (p : Controller) (a b : Word) (n : Nat) :=
  ∃ k, k ≤ n ∧ Acts p a k b

theorem Acts.growth (g : Acts p a n b) : b.length ≤ a.length+n := by
  have h := (g [] [] []).growth
  simp only [pack_length,List.length_nil] at h
  omega

theorem Acts.seq (g : Acts p a n b) (h : Acts q b m c) :
    Acts (p.seq q) a (n+m) c := fun t u v => (g t u v).thenDo (h t u v)

theorem Under.growth (g : Under p a b n) : b.length ≤ a.length+n := by
  obtain ⟨k,h,r⟩ := g
  exact Nat.le_trans r.growth (Nat.add_le_add_left h _)

theorem Under.seq (g : Under p a b n) (h : Under q b c m) : Under (p.seq q) a c (n+m) := by
  obtain ⟨i,u,r⟩ := g
  obtain ⟨j,v,s⟩ := h
  exact ⟨_,Nat.add_le_add u v,r.seq s⟩

theorem Under.mono (g : Under p a b n) (h : n ≤ m) : Under p a b m := by
  obtain ⟨k,v,r⟩ := g
  exact ⟨_,Nat.le_trans v h,r⟩

def Fast (x y : I → Word) :=
  ∃ p g, Polynomial g ∧ ∀ i, Under p (x i) (y i) (g (x i).length)

def put : Word → Controller
  | [] => change .keep .keep .keep
  | x::xs => seq (put xs) (push (some x))

theorem put_bits (x : Word) (a b c) :
    (put x).Run (a,b,c) (1+x.length) (bits x a,b,c) := by
  induction x with
  | nil => exact change_run ..
  | cons i x ih => rw [List.length_cons,← Nat.add_assoc]; exact ih.thenDo (push_run ..)

namespace Fast
variable {x y z : I → Word}

theorem refl (x : I → Word) : Fast x x :=
  ⟨change .keep .keep .keep,_,.const 1,fun _ => ⟨_,Nat.le_refl 1,fun _ _ _ => change_run ..⟩⟩

theorem const (x : I → Word) (b : Word) : Fast x (fun _ => b) := by
  refine ⟨seq drop (seq (push none) (put b)),_,.add (.add (.mul (.const 2) .var) (.const 2))
    (.const (1+(1+b.length))),fun i => ⟨_,Nat.le_refl _,?_⟩⟩
  exact fun _ _ _ => (drop_run ..).thenDo ((push_run ..).thenDo (put_bits ..))

theorem pre (g : Fast x y) (f : J → I) : Fast (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨p,u,h,k⟩ := g
  exact ⟨p,u,h,fun j => k _⟩

theorem congr (g : Fast x y) (h : ∀ i, y i=z i) : Fast x z := (funext h) ▸ g
theorem input (g : Fast x y) (h : ∀ i, x i=z i) : Fast z y := (funext h) ▸ g

theorem growth (g : Fast x y) : ∃ u, Polynomial u ∧ ∀ i, (y i).length ≤ u (x i).length := by
  obtain ⟨_,_,h,k⟩ := g
  exact ⟨_,Polynomial.var.add h,fun i => (k i).growth⟩

theorem trans (g : Fast x y) (h : Fast y z) : Fast x z := by
  obtain ⟨p,a,u,k⟩ := g
  obtain ⟨q,b,v,l⟩ := h
  exact ⟨p.seq q,_,u.add (v.comp (Polynomial.var.add u)),fun i =>
    (k i).seq ((l i).mono (v.mono (k i).growth))⟩

theorem add (g : Fast x y) (u : Word) : Fast x (fun i => u++y i) := by
  apply g.trans
  refine ⟨put u,_,.const (1+u.length),fun i => ⟨_,Nat.le_refl _,?_⟩⟩
  intro a b c
  rw [pack_append]; exact put_bits ..

theorem cons (g : Fast x y) (u : Bool) : Fast x (fun i => u::y i) := g.add [u]

theorem uncons {r : I → Bool} (g : Fast x (fun i => r i::y i)) : Fast x y :=
  g.trans ⟨pop,_,.const 1,fun _ => ⟨_,Nat.le_refl _,fun _ _ _ => pop_run ..⟩⟩

theorem combine (g : Fast x y) (h : Fast x z) (f : Word → Word → Word)
    (ctrl : Controller) (cost : Word → Nat) (k : ∀ x y a b c, ctrl.Run
      (pack y a,pack x.reverse b,c) (cost x) (pack (f x y) a,b,c))
    (e : ∀ w, cost w ≤ 3*w.length+3) : Fast x (fun i => f (y i) (z i)) := by
  obtain ⟨p,a,u,l⟩ := g
  obtain ⟨q,b,v,m⟩ := h
  have size := Polynomial.var.add u
  refine ⟨seq dup (seq p (seq save (seq q ctrl))),_,
    .add (.add (.mul (.const 6) .var) (.const 7)) (u.add (.add
      (.add (.mul (.const 2) size) (.const 3)) (v.add (.add (.mul (.const 3) size) (.const 3))))),
    fun i => ?_⟩
  have r := (l i).growth
  obtain ⟨j,t,d⟩ := l i
  obtain ⟨o,w,b⟩ := m i
  refine ⟨_,?_,fun A B C => (duplicate (x i) A B C).thenDo
    ((d _ _ _).thenDo ((save_run ..).thenDo ((b _ _ _).thenDo (k _ _ _ _ _))))⟩
  have := e (y i)
  dsimp only [id_eq]
  omega

theorem append (g : Fast x y) (h : Fast x z) : Fast x (fun i => y i++z i) := by
  apply g.combine h (·++·) back (fun x => 2*x.length+2)
  · intro a b t v w
    have r := back_run a.reverse (pack b t) v w
    rw [List.reverse_reverse,List.length_reverse,← pack_append] at r
    exact r
  · intro; omega

theorem pair (g : Fast x y) (h : Fast x z) : Fast x (fun i => Circuit.pair (y i) (z i)) :=
  g.combine h _ prepend (fun x => 3*x.length+3) prepend_run (fun _ => Nat.le_refl _)

theorem left (g : Fast x (fun i => Circuit.pair (y i) (z i))) : Fast x y := by
  apply g.trans
  refine ⟨first,_,.add (.mul (.const 5) .var) (.const 8),
    fun i => ⟨_,?_,first_run (y i) (z i)⟩⟩
  simp only [pair_length,id_eq]; omega

theorem right (g : Fast x (fun i => Circuit.pair (y i) (z i))) : Fast x z := by
  apply g.trans
  refine ⟨second,_,.add (.mul (.const 3) .var) (.const 2),
    fun i => ⟨_,?_,second_run (y i) (z i)⟩⟩
  simp only [pair_length,id_eq]; omega

end Fast
end ModalDL.Circuit
