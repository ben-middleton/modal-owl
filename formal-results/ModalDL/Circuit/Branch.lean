import ModalDL.Circuit.Fast

namespace ModalDL.Circuit
open Controller
variable {I J K : Type} {x y z : I → Word} {b : I → Bool}

def signal (f : I → Bool) (i : I) : Word := [f i]

namespace Fast

/-- A finite test on the current top may be saved as a bit. -/
theorem observe (g : Fast x y) (test : Heads → Bool)
    (e : ∀ i t u v, test (read (pack (y i) t,u,v))=b i) : Fast x (signal b) := by
  obtain ⟨p,a,j,k⟩ := const y [true]
  obtain ⟨q,h,r,l⟩ := const y [false]
  apply g.trans
  refine ⟨branch test p q,_,.add (j.add r) (.const 1),fun i => ?_⟩
  dsimp only [signal]
  cases eq : b i with
  | true =>
    obtain ⟨n,h,s⟩ := k i
    exact ⟨n+1,by omega,fun t u v => Controller.left test ((e i t u v).trans eq) (s t u v)⟩
  | false =>
    obtain ⟨n,h,s⟩ := l i
    exact ⟨n+1,by omega,fun t u v => Controller.right test ((e i t u v).trans eq) (s t u v)⟩

theorem isCons (g : Fast x y) : Fast x (signal (fun i => !(y i).isEmpty)) := by
  apply g.observe active
  intro i a b c; cases y i <;> rfl

theorem bit (g : Fast x (fun i => b i::y i)) : Fast x (signal b) :=
  g.observe top (fun _ _ _ _ => rfl)

theorem branch (test : Fast x (signal b)) (yes : J → I) (no : K → I)
    (left : ∀ i, b i=true → ∃ j, yes j=i) (right : ∀ i, b i=false → ∃ j, no j=i)
    (l : Fast (fun j => x (yes j)) (fun j => y (yes j)))
    (r : Fast (fun j => x (no j)) (fun j => y (no j))) : Fast x y := by
  apply (test.append (refl x)).trans
  obtain ⟨p,a,g,h⟩ := l
  obtain ⟨q,d,u,v⟩ := r
  refine ⟨Controller.branch top (seq pop p) (seq pop q),_,.add (g.add u) (.const 2),fun i => ?_⟩
  change Under _ (b i :: x i) _ _
  cases eq : b i with
  | true =>
    obtain ⟨j,rfl⟩ := left i eq
    obtain ⟨n,k,e⟩ := h j
    have m := g.mono (Nat.le_succ (x (yes j)).length)
    refine ⟨1+n+1,?_,fun s t w => Controller.left top rfl ((pop_run ..).thenDo (e s t w))⟩
    simp only [signal,List.cons_append,List.nil_append,List.length_cons]
    have j := Nat.le_trans k m
    simp only [Nat.succ_eq_add_one] at j
    omega
  | false =>
    obtain ⟨j,rfl⟩ := right i eq
    obtain ⟨n,k,e⟩ := v j
    have m := u.mono (Nat.le_succ (x (no j)).length)
    refine ⟨1+n+1,?_,fun s t w => Controller.right top rfl ((pop_run ..).thenDo (e s t w))⟩
    simp only [signal,List.cons_append,List.nil_append,List.length_cons]
    have j := Nat.le_trans k m
    simp only [Nat.succ_eq_add_one] at j
    omega

theorem split (test : Fast x (signal b))
    (l : Fast (fun j : {i // b i=true} => x j.val) (fun j => y j.val))
    (r : Fast (fun j : {i // b i=false} => x j.val) (fun j => y j.val)) :
    Fast x y :=
  test.branch Subtype.val Subtype.val (fun i h => ⟨⟨i,h⟩,rfl⟩)
    (fun i h => ⟨⟨i,h⟩,rfl⟩) l r

theorem cond (test : Fast x (signal b)) (g : Fast x y) (h : Fast x z) :
    Fast x (fun i => if b i then y i else z i) := by
  apply test.split
  · exact (g.pre Subtype.val).congr (fun i => by simp [i.property])
  · exact (h.pre Subtype.val).congr (fun i => by simp [i.property])

theorem prefixBit (g : Fast x (signal b)) (h : Fast x y) : Fast x (fun i => b i::y i) :=
  g.append h

theorem not (g : Fast x (signal b)) : Fast x (signal (fun i => !(b i))) :=
  (g.cond (const _ [false]) (const _ [true])).congr fun i => by cases h : b i <;> simp [signal,h]

theorem eqBit {d : I → Bool} (g : Fast x (signal b)) (h : Fast x (signal d)) :
    Fast x (signal (fun i => b i == d i)) :=
  (g.cond h h.not).congr fun i => by cases e : b i <;> cases r : d i <;> simp [signal,e,r]

theorem bool {A : Type} (X Y : Bool → A → Word)
    (test : Fast (fun i : Bool × A => X i.1 i.2) (signal Prod.fst))
    (t : Fast (X true) (Y true)) (f : Fast (X false) (Y false)) :
    Fast (fun i : Bool × A => X i.1 i.2) (fun i => Y i.1 i.2) := by
  apply test.branch (Prod.mk true) (Prod.mk false)
  · exact fun ⟨_,b⟩ e => ⟨b,by simp; exact e⟩
  · exact fun ⟨_,b⟩ e => ⟨b,by simp; exact e⟩
  · exact t
  · exact f

end Fast
end ModalDL.Circuit
