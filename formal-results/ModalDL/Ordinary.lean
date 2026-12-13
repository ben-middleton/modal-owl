import ModalDL.Reduction

/-! Produce actual ordinary DL tasks for every oracle call. The only
additional unary symbols are the m labels. A test of nonemptiness does
not change the rigid vocabulary or the key antecedents. -/
namespace ModalDL.DL
variable {s : Sig} {d : DataMap} {m : Nat}

@[simp] theorem fin_mem {n} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩

def Term.allOf {A M} : List (Term s A M) → Term s A M
  | [] => .top
  | c :: cs => .conj c (.allOf cs)

def Term.anyOf {A M} : List (Term s A M) → Term s A M
  | [] => .bot
  | c :: cs => .disj c (.anyOf cs)

def Term.polarity {A M} (c : Term s A M) : Bool → Term s A M
  | true => c
  | false => .neg c

theorem plain_all (l : Marked s d m) (cs : List (Plain s m)) (x) :
    plain l (.allOf cs) x ↔ ∀ c ∈ cs, plain l c x := by
  induction cs <;> simp [Term.allOf,plain, *]

theorem plain_disj (l : Marked s d m) (c e : Plain s m) (x) :
    plain l (c.disj e) x ↔ plain l c x ∨ plain l e x := by
  simp only [Term.disj,plain]
  by_cases h : plain l c x <;> simp [h]

theorem plain_any (l : Marked s d m) (cs : List (Plain s m)) (x) :
    plain l (.anyOf cs) x ↔ ∃ c ∈ cs, plain l c x := by
  induction cs <;> simp [Term.anyOf,plain_disj,Term.bot,plain, *]

theorem plain_sign (l : Marked s d m) (c : Plain s m) (b : Bool) (x) :
    plain l (c.polarity b) x ↔ (plain l c x ↔ b = true) := by
  cases b <;> simp [Term.polarity,plain]

namespace Query

def pattern (t : Bits m) : Plain s m :=
  .allOf ((List.finRange m).map fun i => (Term.label i).polarity (t i))

def person (a : Fin s.names) : Plain s m := .nom (.inl a)

def named (s : Sig) (m : Nat) : Plain s m :=
  .anyOf ((List.finRange s.names).map person)

def permitted (g : Diagram s.names m) : Plain s m :=
  .disj (named s m) (.anyOf (((vectors m).filter g.allowed).map pattern))

theorem pattern_iff (l : Marked s d m) (t : Bits m) (x) :
    plain l (pattern t) x ↔ l.bits x = t := by
  simp only [pattern,plain_all,List.forall_mem_map,fin_mem,forall_const,plain_sign,plain]
  exact ⟨fun h => funext fun i => Bool.eq_iff_iff.mpr (h i),fun h i => by rw [h]⟩

theorem any_map {X Y} (xs : List X) (f : X → Y) (g : Y → Prop) :
    (∃ y ∈ xs.map f, g y) ↔ (∃ x ∈ xs, g (f x)) := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,List.mem_map_of_mem hx,h⟩

theorem named_iff (l : Marked s d m) (x) :
    plain l (named s m) x ↔ ∃ a, x = l.loc.rigid a := by
  simp only [named,plain_any,any_map,person,plain,Local.rigid,fin_mem,true_and]

theorem permitted_iff (l : Marked s d m) (g : Diagram s.names m) (x) :
    plain l (permitted g) x ↔
      ((∀ a, x ≠ l.loc.rigid a) → g.allowed (l.bits x) = true) := by
  simp only [permitted,plain_disj,named_iff,plain_any,any_map,List.mem_filter,
    mem_vectors,true_and,pattern_iff]
  constructor
  · rintro (⟨a,h⟩|⟨v,h,e⟩) hx
    · exact (hx a h).elim
    · exact e.symm ▸ h
  · intro h
    by_cases hn : ∃ a, x = l.loc.rigid a
    · exact Or.inl hn
    · exact Or.inr ⟨_,h (fun a ha => hn ⟨a,ha⟩),rfl⟩

def guards (t : Flat s m) (g : Diagram s.names m) : List (Plain s m × Plain s m) :=
  [(.top,permitted g)] ++
  ((List.finRange m).map fun i => (t.body i,.label i)) ++
  ((List.finRange s.names).map fun a => (person a,pattern (g.fixed a))) ++
  ((List.finRange s.names).flatMap fun a =>
    (List.finRange s.names).map fun b => (person a,(person b).polarity (g.same a b)))

def obligation (t : Flat s m) : Need s.names m → List (Plain s m)
  | .point => t.task.here
  | .goal => t.task.there
  | .named a i => [.conj (person a) (t.body i)]
  | .other v i => [.conj (.neg (named s m)) (.conj (pattern v) (t.body i))]

def localTest (t : Flat s m) (g : Diagram s.names m) (q : Need s.names m) :
    Task s (Plain s m) :=
  { t.task with sub := t.task.sub ++ guards t g, here := obligation t q, there := [] }

abbrev GCI (l : Marked s d m) (p : Plain s m × Plain s m) :=
  ∀ x, plain l p.1 x → plain l p.2 x

theorem guards_iff (t : Flat s m) (g : Diagram s.names m) (l : t.State d) :
    (∀ p ∈ guards t g, GCI l.val p) ↔ Admits (t.problem d) g l := by
  simp only [guards,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,List.forall_mem_map,List.forall_mem_flatMap,fin_mem,forall_const,GCI]
  simp only [person,plain_sign,pattern_iff,permitted_iff,plain,true_implies,
    forall_eq,Local.rigid]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,e⟩ => ⟨e,c,fun x i => b i x,a⟩,
    fun h => ⟨⟨⟨h.cover,fun i x => h.refl x i⟩,h.stable⟩,h.eq⟩⟩

theorem obligation_iff (t : Flat s m) (q : Need s.names m) (l : t.State d) :
    Required (plain l.val) (obligation t q) ↔ q.holds (t.problem d) l := by
  cases q with
  | point | goal => exact Iff.rfl
  | named a i => simp [Required,obligation,person,plain,Need.holds,Flat.problem,Local.rigid]
  | other v i =>
    simp [Required,obligation,plain,pattern_iff,named_iff,Need.holds,Flat.problem,Unnamed]

theorem local_iff (t : Flat s m) (d : DataMap) (g : Diagram s.names m) (q : Need s.names m) :
    Ordinary (localTest t g q) d ↔ ∃ l, Admits (t.problem d) g l ∧ q.holds (t.problem d) l := by
  constructor
  · rintro ⟨l,h,req,_⟩
    let w : t.State d := ⟨l,h.roles,h.datas,fun _ hp => h.sub _ (List.mem_append_left _ hp),h.keys⟩
    exact ⟨w,(guards_iff t g w).mp (fun _ hp => h.sub _ (List.mem_append_right _ hp)),
      (obligation_iff t q w).mp req⟩
  · rintro ⟨l,good,h⟩
    refine ⟨l.val,⟨l.property.roles,l.property.datas,?_,l.property.keys⟩,
      (obligation_iff t q l).mpr h,by simp [localTest,Required]⟩
    intro p hp
    rcases List.mem_append.mp hp with h' | h'
    · exact l.property.sub _ h'
    · exact (guards_iff t g l).mpr good p h'

def oracle (t : Flat s m) (check : Task s (Plain s m) → Bool) : Oracle s.names m :=
  fun g q => check (localTest t g q)

theorem correct (t : Flat s m) (d : DataMap) (check : Task s (Plain s m) → Bool)
    (ok : ∀ g q, check (localTest t g q) = true ↔ Ordinary (localTest t g q) d) :
    Correct (t.problem d) (oracle t check) :=
  fun g q => (ok g q).trans (local_iff t d g q)

theorem decide (t : Input s) (d : DataMap) (check : Task s (Plain s (table t).length) → Bool)
    (ok : ∀ g q, check (localTest (compile t) g q) = true ↔ Ordinary (localTest (compile t) g q) d) :
    (Elimination.run (oracle (compile t) check)).any Prod.fst = true ↔ Holds t d :=
  (Elimination.run_correct (correct _ d check ok)).trans (compile_correct t d).symm

end Query
end ModalDL.DL
