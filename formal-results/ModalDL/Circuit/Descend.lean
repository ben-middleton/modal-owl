import ModalDL.Circuit.Loop

namespace ModalDL.Circuit
variable {I J K : Type} {x y z : I → Word} {g : I → Bool}

namespace Fast
theorem descend {p q : Nat → Nat} (step : Fast x z)
    (rank room : I → Nat) (hp : Polynomial p) (hq : Polynomial q)
    (budget : ∀ i, rank i ≤ p (x i).length ∧ (x i).length ≤ room i ∧ room i ≤ q (x i).length)
    (move : ∀ i, z i=false::y i ∨ ∃ j, z i=true::x j ∧ y i=y j ∧
        rank j < rank i ∧ room j ≤ room i) : Fast x y := by
  have path (i : I) : ∃ n, n ≤ rank i+1 ∧ Chain x z (room i) (true::x i) n (false::y i) := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      have start := (budget i).2.1
      rcases move i with e|⟨j,a,b,c,d⟩
      · exact ⟨1,by omega,.next i start (by rw [e]; exact .refl _)⟩
      obtain ⟨n,g,u⟩ := ih j c
      exact ⟨n+1,by omega,.next i start (by rw [a,b]; exact u.mono d)⟩
  apply Fast.loop ((refl x).cons true) step (hp.add (.const 1)) hq
  intro i
  obtain ⟨n,e,k⟩ := path i
  exact ⟨n,Nat.le_trans e (Nat.succ_le_succ (budget i).1),k.mono (budget i).2.2⟩

theorem shorter (step : Fast x z)
    (move : ∀ i, z i=false::y i ∨ ∃ j, z i=true::x j ∧ y i=y j ∧ (x j).length < (x i).length) :
    Fast x y := by
  apply descend step (fun i => (x i).length) (fun i => (x i).length) .var .var
    (fun _ => ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩)
  intro i
  rcases move i with k|⟨j,a,b,c⟩
  · exact .inl k
  · exact .inr ⟨j,a,b,c,Nat.le_of_lt c⟩

theorem casesWord {A : Type} {x y : Word → A → Word}
    (test : Fast (fun v : Word × A => x v.1 v.2) (fun v => v.1))
    (nil : Fast (x []) (y []))
    (cons : Fast (fun i : Bool × Word × A => x (i.1::i.2.1) i.2.2)
      (fun i => y (i.1::i.2.1) i.2.2)) :
    Fast (fun v : Word × A => x v.1 v.2) (fun v => y v.1 v.2) := by
  apply test.isCons.branch (fun v : Bool × Word × A => (v.1::v.2.1,v.2.2)) (Prod.mk [])
  · rintro ⟨_|⟨h,t⟩,a⟩ k
    · contradiction
    · exact ⟨(h,t,a),rfl⟩
  · rintro ⟨_|_,a⟩ k
    · exact ⟨a,rfl⟩
    · contradiction
  exact cons
  exact nil

theorem casesOn {A : Type} {a : I → List A} (test : Fast x (signal fun i => !(a i).isEmpty))
    {empty : J → I} {full : K → I}
    (e : ∀ i, a i=[] → ∃ j, empty j=i)
    (f : ∀ i v vs, a i=v::vs → ∃ j, full j=i)
    (nil : Fast (fun j => x (empty j)) (fun j => y (empty j)))
    (cons : Fast (fun j => x (full j)) (fun j => y (full j))) : Fast x y := by
  apply test.branch full empty
  · intro i k; cases h : a i with
    | nil => simp [h] at k
    | cons => exact f i _ _ h
  · intro i k; apply e; simpa using k
  exact cons
  exact nil

theorem first {a b : I → Word} :
    Fast (fun i => Circuit.pair (a i) (b i)) a := (refl _).left

theorem second {a b : I → Word} :
    Fast (fun i => Circuit.pair (a i) (b i)) b := (refl _).right

theorem true_ (x : I → Word) : Fast x (signal (fun _ => true)) := const _ _
theorem false_ (x : I → Word) : Fast x (signal (fun _ => false)) := const _ _

theorem iteBit {f h : I → Bool} (t : Fast x (signal g)) (a : Fast x (signal f))
    (b : Fast x (signal h)) : Fast x (signal (fun i => if g i then f i else h i)) :=
  (t.cond a b).congr fun i => by simp [signal]; split <;> rfl

theorem and {f : I → Bool} (t : Fast x (signal g)) (a : Fast x (signal f)) :
    Fast x (signal (fun i => g i && f i)) :=
  (t.iteBit a (false_ _)).congr (fun i => by cases e : g i <;> simp [signal,e])

theorem or {f : I → Bool} (t : Fast x (signal g)) (a : Fast x (signal f)) :
    Fast x (signal (fun i => g i || f i)) :=
  (t.iteBit (true_ _) a).congr (fun i => by cases e : g i <;> simp [signal,e])

end Fast
end ModalDL.Circuit
