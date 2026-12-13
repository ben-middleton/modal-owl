import ModalDL.Demand.Local

/-! Recover the vector of an uncovered object with one consistency
test per bit. The ordinary oracle returns only yes or no. -/
namespace ModalDL.Demand
open DL
variable {n m : Nat} {p : Problem n m} {v : Plan n m}
  {pool used : Types m} {q : Need n m} {check : Check n m}

def refineBits (probe : Prefix m → Bool) : List (Fin m) → Prefix m → Prefix m
  | [], a => a
  | i::is, a => refineBits probe is ((i,!probe ((i,false)::a))::a)

def read : Prefix m → Bits m
  | [], _ => false
  | (i,b)::xs, j => if i=j then b else read xs j

def pick (run : Mode m → Bool) :=
  read (refineBits (fun a => run (.probe a)) (List.finRange m) [])

theorem refineBits_exact {P : Bits m → Prop} {probe : Prefix m → Bool}
    (e : ∀ a, probe a=true ↔ ∃ t, P t ∧ agrees t a) (xs : List (Fin m)) (a)
    (g : ∃ t, P t ∧ agrees t a) :
    let b := refineBits probe xs a
    (∃ t, P t ∧ agrees t b) ∧
    (∀ i ∈ xs, ∃ y, (i,y) ∈ b) ∧ (∀ z ∈ a, z ∈ b) := by
  induction xs generalizing a with
  | nil => exact ⟨g,by simp,fun _ h => h⟩
  | cons i xs ih =>
    have ext : ∃ t, P t ∧ agrees t ((i,!probe ((i,false)::a))::a) := by
      cases u : probe ((i,false)::a) with
      | true => exact (e _).mp u
      | false =>
        obtain ⟨t,f,h⟩ := g
        refine ⟨t,f,?_⟩
        simp only [agrees,List.forall_mem_cons,Bool.not_false]
        refine ⟨?_,h⟩
        cases j : t i with
        | true => rfl
        | false =>
          have b := (e ((i,false)::a)).mpr ⟨t,f,by
            simp only [agrees,List.forall_mem_cons]; exact ⟨j,h⟩⟩
          exact Bool.noConfusion (u.symm.trans b)
    obtain ⟨h,g,k⟩ := ih _ ext
    refine ⟨h,?_,fun z hz => k z (List.mem_cons_of_mem _ hz)⟩
    rintro j hj
    rcases List.mem_cons.mp hj with rfl|f
    · exact ⟨_,k _ (List.mem_cons_self ..)⟩
    · exact g j f

theorem read_exact {t : Bits m} {a} (h : agrees t a) {i} (g : ∃ b, (i,b) ∈ a) :
    read a i = t i := by
  induction a with
  | nil => simp at g
  | cons z zs ih =>
    obtain ⟨j,b⟩ := z
    rw [read]
    split
    · subst j
      exact (h _ (List.mem_cons_self ..)).symm
    · rename_i e
      obtain ⟨c,hc⟩ := g
      exact ih (fun _ u => h _ (List.mem_cons_of_mem _ u)) ⟨c,
        (List.mem_cons.mp hc).resolve_left (fun eq => e (Prod.mk.inj eq).1.symm)⟩

theorem pick_spec (h : Correct p check) (yes : check v pool used q .broad=true)
    (no : check v pool used q .narrow=false) :
    pick (check v pool used q) ∈ pool ∧ pick (check v pool used q) ∉ used := by
  let P : Bits m → Prop := fun t => ∃ s, base p v s ∧ target p v s q ∧ within p v pool s ∧
    ∃ x, free p v s x ∧ ¬localOK p used s x ∧ p.bits s x=t
  have e (a : Prefix m) : check v pool used q (.probe a)=true ↔ ∃ t, P t ∧ agrees t a := by
    rw [h ..]
    constructor
    · rintro ⟨s,b,g,k,x,f,z,r⟩
      exact ⟨_,⟨s,b,g,k,x,f,z,rfl⟩,r⟩
    · rintro ⟨_,⟨s,b,g,k,x,f,z,rfl⟩,r⟩
      exact ⟨s,b,g,k,x,f,z,r⟩
  have possible : ∃ t, P t ∧ agrees t [] := by
    obtain ⟨s,b,g,k,_⟩ := (h ..).mp yes
    have bad : ¬covered p v used s := fun a =>
      Bool.noConfusion (no.symm.trans ((h ..).mpr ⟨s,b,g,k,a⟩))
    simp only [covered,Classical.not_forall,not_imp] at bad
    obtain ⟨x,f,z⟩ := bad
    exact ⟨_,⟨s,b,g,k,x,f,z,rfl⟩,by simp [agrees]⟩
  obtain ⟨⟨t,⟨s,_,_,g,x,f,j,e'⟩,w⟩,k,_⟩ := refineBits_exact e (List.finRange m) [] possible
  have a : pick (check v pool used q) = t := funext fun i => read_exact w (k i (fin_mem _))
  rw [a,←e']
  exact ⟨g x f,fun b => j (.inl b)⟩

end ModalDL.Demand
