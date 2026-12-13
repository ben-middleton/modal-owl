import ModalDL.OWL.InputSize

namespace ModalDL.OWL.Size
open Time DL
variable {s : Sig} {A : Type}

theorem clean {f : A → Expr s} (xs : List A) (h : ∀ a, bodies (f a)=[]) :
    bodies (union (xs.map f))=[] := by
  induction xs <;> simp [union,Term.allOf,bodies,h] at * <;> assumption

theorem layer_bound (t : Table s) (c : Concept s) :
    (bodies (layer (ref t) c)).length≤1 := by
  cases c with
  | oneOf as => rw [layer,clean as (fun _ => rfl)]; exact Nat.zero_le _
  | card op _ _ _ | dataCard op _ _ _ => cases op <;> exact Nat.zero_le _
  | _ => first | exact Nat.zero_le _ | exact Nat.le_refl 1

def occurrencesAt (l : List (Expr s × Expr s)) :=
  ((l.map Prod.fst).flatMap bodies).length+((l.map Prod.snd).flatMap bodies).length

theorem def_bound (t : Table s) : occurrencesAt (definitions t) ≤ 2*t.length := by
  have aux (xs : Table s) : occurrencesAt (xs.flatMap
      (fun c => [(ref t c,layer (ref t) c),(layer (ref t) c,ref t c)])) ≤ 2*xs.length := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons c xs ih =>
      have := layer_bound t c
      simp only [occurrencesAt,List.flatMap_cons,List.cons_append,List.nil_append,
        List.map_cons,List.length_cons,List.length_append,show bodies (ref t c)=[] by rfl,
        List.length_nil] at *
      omega
  exact aux t

theorem empty_roots {f : A → Expr s} {xs : List A}
    (h : ∀ a ∈ xs, bodies (f a)=[]) : (xs.map f).flatMap bodies=[] := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.flatMap_cons,h _ (List.mem_cons_self ..),
      ih (fun a u => h a (List.mem_cons_of_mem _ u)),List.nil_append]

theorem all_clean (t : Table s) (l : Law s) :
    ∀ p ∈ l.inclusions t, bodies p.1=[] ∧ bodies p.2=[] := by
  have n (xs : List (Concept s)) : bodies (union (xs.map (ref t)))=[] :=
    clean xs (fun _ => rfl)
  cases l <;>
    simp only [Law.inclusions,Law.eqv,Law.apart,List.forall_mem_append,List.forall_mem_flatMap,
      List.forall_mem_map,List.forall_mem_cons] <;>
    simp [Law.rigid,Law.func,Term.only,bodies,OWL.data,n,ref]

theorem assertions (t : Table s) (a : Fact s) : bodies (a.actual t)=[] := by
  cases a with
  | member => rfl
  | edge b _ _ _ | datum b _ _ _ => cases b <;> rfl

theorem keys (t : Table s) (l : Law s) : ∀ k ∈ l.keys t, bodies k.cls=[] := by
  cases l <;> simp [Law.keys,Key.map,ref,bodies]

theorem normalized (o : Document s) (t : Table s) :
    ((o.normalize t).input.roots.flatMap bodies).length ≤ 2*t.length := by
  have c : ∀ p ∈ o.laws.flatMap (fun l => l.inclusions t),
      bodies p.1=[] ∧ bodies p.2=[] := by
    intro p hp
    obtain ⟨l,_,e⟩ := List.mem_flatMap.mp hp
    exact all_clean t l _ e
  have k : ∀ p ∈ o.laws.flatMap (fun l => l.keys t), bodies p.cls=[] := by
    intro p hp
    obtain ⟨l,_,e⟩ := List.mem_flatMap.mp hp
    exact keys t l _ e
  simp only [Document.normalize,Task.roots,List.map_append,List.flatMap_append,
    empty_roots (f:=Prod.fst) (fun p h => (c p h).1),
    empty_roots (f:=Prod.snd) (fun p h => (c p h).2),
    empty_roots (f:=Key.cls) k,empty_roots (f:=fun a => Fact.actual t a)
      (fun a _ => assertions t a),List.flatMap_nil,List.nil_append,List.append_nil,
    List.length_append]
  exact def_bound t

def taskFor (o : Document s) (q : Ask s) := (q.question o).test (q.ontology o)

theorem exact_roots (o : Document s) (q : Ask s) :
    (taskFor o q).roots.flatMap bodies = (q.ontology o).input.roots.flatMap bodies := by
  cases q <;> simp [taskFor,Ask.question,Ask.translate,Time.Question.test,
    Ontology.counter,Ontology.actual,Ontology.outside,Task.roots,bodies,ref,Ontology.noGoal]

theorem slots (o : Document s) (q : Ask s) :
    s.names+(table (taskFor o q)).length ≤ (D.pair (Code.document o) (Code.question q)).mass := by
  apply Nat.le_trans _ (input o q)
  apply Nat.add_le_add_left
  apply Nat.le_trans (distinct_length _)
  rw [exact_roots]
  exact normalized o _

end ModalDL.OWL.Size
