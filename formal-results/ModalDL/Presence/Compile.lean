import ModalDL.Presence.Semantics
import ModalDL.Outer.Questions

/-! Modal operands and Boolean connectives use the shared carrier.
Guard only the public test, local predicates and role endpoints. -/
namespace ModalDL.Presence
open DL OWL
variable {s : Sig} {d : Directory}

def E : Concept s := .atom 0
def whenHere (c : Concept s) : Concept s := .neg (.both E (.neg c))

def body : Concept s → Concept s
  | .top => E
  | .bot => .bot
  | .atom i => .both E (.atom (i+1))
  | .oneOf as => .both E (.oneOf as)
  | .neg c => .neg (body c)
  | .both c e => .both (body c) (body e)
  | .either c e => .either (body c) (body e)
  | .some r c => .both E (.some r (.both E (body c)))
  | .only r c => .both E (.only r (whenHere (body c)))
  | .value r a => .both E (.some r (.both E (.oneOf [a])))
  | .card op k r c => .both E (.card op k r (.both E (body c)))
  | .possible c => .possible (body c)
  | .necessary c => .necessary (body c)
  | c => .both E c

def guard (c : Concept s) : Concept s := .both E (body c)

def lower : Law s → Law s
  | .sub c e => .sub (guard c) (guard e)
  | .equivalent cs => .equivalent (cs.map guard)
  | .disjoint cs => .disjoint (cs.map guard)
  | .disjointUnion i cs => .disjointUnion (i+1) (cs.map guard)
  | .domain r c => .sub (.both E (.some r E)) (guard c)
  | .range r c => .sub E (.only r (whenHere (guard c)))
  | .functional r => .sub E (.card .maximum 1 r E)
  | .inverseFunctional r => .sub E (.card .maximum 1 r.inv E)
  | .dataDomain p c => .dataDomain p (whenHere (guard c))
  | .key k => .key (k.map guard)
  | a => a

def actual : Fact s → Fact s
  | .member a c => .member a (guard c)
  | a => a

def people (s : Sig) : List (Person s) :=
  (List.finRange s.names).map Sum.inl ++ (List.finRange s.aux).map Sum.inr

def compile (o : Document s) : Document s where
  laws := .sub .top (.some .top E) :: o.laws.map lower
  facts := (people s).map (fun a => .member a E) ++ o.facts.map actual

def question : Ask s → Ask s
  | .consistency => .consistency
  | .satisfiability c => .satisfiability (guard c)
  | .instanceOf a c => .instanceOf a (guard c)
  | .subclass c e => .subclass (guard c) (guard e)

theorem when_here (f : Frame s d.map) (c : Concept s) (w x) :
    truth d f (whenHere c) w x ↔ (live f w x → truth d f c w x) := by
  simp [whenHere,truth,E,live]

theorem body_truth (f : Frame s d.map) (c : Concept s) (w x) :
    truth d f (body c) w x ↔ holdsAt d f c w x := by
  induction c generalizing w x <;> simp [body,holdsAt,truth,when_here,E,live, *]

theorem guard_truth (f : Frame s d.map) (c : Concept s) (w x) :
    truth d f (guard c) w x ↔ member d f c w x := by
  exact and_congr Iff.rfl (body_truth ..)

theorem setup (o : Document s) (f : Frame s d.map) :
    (compile o).models d f ↔ Domains f ∧
      (∀ w, ∀ l ∈ o.laws, (lower l).holds d f w) ∧ (∀ a ∈ o.facts, (actual a).holds d f) := by
  have every (a : Person s) : a ∈ people s := by cases a <;> simp [people,fin_mem]
  simp only [Document.models,compile,List.forall_mem_cons,List.forall_mem_map,List.forall_mem_append,
    Law.holds,Fact.holds,truth,E,Local.rel,Role.eval,Domains,live,every,true_implies,true_and]
  constructor
  · rintro ⟨h,names,facts⟩
    exact ⟨⟨fun w => (h w).1 (Classical.choice (f.loc w).inhabited),names⟩,fun w => (h w).2,facts⟩
  · rintro ⟨⟨ne,names⟩,laws,facts⟩
    exact ⟨fun w => ⟨fun _ => ne w,laws w⟩,names,facts⟩

private theorem forget_path (f : Frame s d.map) (w) (rs) (x y) :
    path f w rs x y → walk (f.loc w).rel rs x y := by
  induction rs generalizing x with
  | nil => exact id
  | cons _ _ ih =>
    rintro ⟨z,⟨_,h,_⟩,tail⟩
    exact ⟨z,h,ih z tail⟩


theorem guard_union (f : Frame s d.map) (cs : List (Concept s)) (w x) :
    (∃ c ∈ cs.map guard, truth d f c w x) ↔ ∃ c ∈ cs, member d f c w x := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨c,hmem,rfl⟩ := List.mem_map.mp hc
    exact ⟨c,hmem,(guard_truth f c w x).mp h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(guard_truth f c w x).mpr h⟩

theorem restrict_law (f : Frame s d.map) (w) (l : Law s) :
    (lower l).holds d f w → law d f w l := by
  cases l <;> simp only [lower,Law.holds,law,key,Key.map,Key.holds,guard_truth,
    List.pairwise_map,guard_union,when_here,truth,Functional]
  all_goals try exact id
  case disjointUnion i cs =>
    rintro ⟨union,disjoint⟩
    refine ⟨fun x => ⟨fun h => (union x).mp h.2.2,?_⟩,disjoint⟩
    intro h
    obtain ⟨c,_,hc⟩ := h
    exact ⟨hc.1,hc.1,(union x).mpr (by exact ⟨c,by assumption,hc⟩)⟩
  case chain => exact fun h x y _ _ hp => h _ _ (forget_path f w _ x y hp)
  case sameRoles | disjointRoles => exact fun h => h.imp (fun g x y _ _ => g x y)
  case inverse | symmetric | asymmetric => exact fun h x y _ _ => h x y
  case domain => exact fun h x hx yy => h x ⟨hx,yy⟩
  case reflexive | irreflexive => exact fun h x _ => h x
  case transitive => exact fun h x y z _ _ _ => h x y z
  case dataSub | dataRange => exact fun h x y _ => h x y
  case sameData | disjointData => exact fun h => h.imp (fun g x y _ => g x y)
  case dataFunctional => exact fun h x y z _ => h x y z
  case key =>
    intro h a b ha hb obj dat
    apply h a b ha hb _ dat
    intro r hr
    obtain ⟨z,_,xz,yz⟩ := obj r hr
    exact ⟨z,xz,yz⟩

theorem restrict_model (o : Document s) (f : Frame s d.map) :
    Outer.model (compile o) d f → Models o d f := by
  rw [Outer.model,setup]
  rintro ⟨shared,dom,laws,facts⟩
  refine ⟨shared,dom,fun w l hl => restrict_law f w l (laws w l hl),?_⟩
  intro a ha
  have h := facts a ha
  cases a <;> simpa only [actual,Fact.holds,guard_truth,fact] using h

end ModalDL.Presence
