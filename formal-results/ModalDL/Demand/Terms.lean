import ModalDL.Demand.Search

/-! Compile the tests into the same ordinary DL used for deletion.
The shared restrictions need list only the excluded vectors. -/
namespace ModalDL.Demand.Terms
open DL Query
variable {s : Sig} {m : Nat} {d : DataMap}

abbrev View (s : Sig) (m : Nat) := Plan s.names m
abbrev Test (s : Sig) (m : Nat) := Plain s m × Plain s m

def constrain (b : Choice s.names m × Bool) : Test s m :=
  match b.1 with
  | .label a i => (person a,(Term.label i).polarity b.2)
  | .same a u => (person a,(person u).polarity b.2)

def available (v : View s m) : Plain s m :=
  if v.pin then .neg (named s m) else .top

def bans (pool : Types m) := (vectors m).filter fun t => decide (t ∉ pool)

def guards (t : Flat s m) (v : View s m) (pool : Types m) : List (Test s m) :=
  v.facts.map constrain ++ (List.finRange m).map (fun i => (t.body i,.label i)) ++
  (bans pool).map (fun b => (available v,.neg (pattern b)))

def permit (t : Flat s m) (used : Types m) : Plain s m :=
  .disj (.anyOf (used.map pattern))
    (.allOf ((List.finRange m).map (fun i => (Term.neg (.label i)).disj (t.body i))))

def fragment (a : Prefix m) : Plain s m :=
  .allOf (a.map fun z => (Term.label z.1).polarity z.2)

def obligation (t : Flat s m) (v : View s m) : Need s.names m → List (Plain s m)
  | .point => t.task.here
  | .goal => t.task.there
  | .named a i => [.conj (person a) (t.body i)]
  | .other b i => [.conj (available v) (.conj (pattern b) (t.body i))]

def filter (t : Flat s m) (v : View s m) (used : Types m) : Mode m → List (Test s m)
  | .narrow => [(available v,permit t used)]
  | _ => []

def seek (t : Flat s m) (v : View s m) (used : Types m) : Mode m → List (Plain s m)
  | .probe a => [.conj (available v) (.conj (.neg (permit t used)) (fragment a))]
  | _ => []

def query (t : Flat s m) (v : View s m) (pool used : Types m) (q : Need s.names m) (z : Mode m) :
    Task s (Plain s m) :=
  { t.task with sub := t.task.sub ++ (guards t v pool ++ filter t v used z),
                here := obligation t v q, there := seek t v used z }

variable (t : Flat s m) (v : View s m) (pool used : Types m) (l : t.State d)

theorem available_iff (x) :
    plain l.val (available v) x ↔ free (t.problem d) v l x := by
  cases g : v.pin <;> simp [available,g,free,Unnamed,Flat.problem,plain,named_iff]

theorem constrain_iff (b : Choice s.names m × Bool) :
    GCI l.val (constrain b) ↔ (observed (t.problem d) l b.1 ↔ b.2=true) := by
  rcases b with ⟨c,r⟩
  cases c <;> simp only [constrain,GCI,person,plain_sign,plain,forall_eq] <;> rfl

theorem guards_iff :
    (∀ u ∈ guards t v pool, GCI l.val u) ↔
    base (t.problem d) v l ∧ within (t.problem d) v pool l := by
  simp only [guards,List.forall_mem_append,List.forall_mem_map,
    constrain_iff,fin_mem,forall_const]
  refine and_congr (and_congr Iff.rfl ?_) ?_
  · exact ⟨fun h x i => h i x,fun h i x => h x i⟩
  · simp only [bans,List.mem_filter,mem_vectors,true_and,decide_eq_true_eq,
      GCI,available_iff,plain,pattern_iff]
    constructor
    · intro g x f
      exact Classical.byContradiction (fun h => g _ h x f rfl)
    · intro g b hb x f e
      subst b
      exact hb (g x f)

theorem permit_iff (x) :
    plain l.val (permit t used) x ↔ localOK (t.problem d) used l x := by
  simp only [permit,plain_disj,plain_any,any_map,pattern_iff,plain_all,List.forall_mem_map,
    fin_mem,forall_const,plain]
  refine or_congr ?_ ?_
  · exact ⟨fun ⟨_,g,e⟩ => by subst_vars; exact g,fun h => ⟨_,h,rfl⟩⟩
  · exact ⟨fun h i e => (h i).resolve_left (fun u => u e),
      fun h i => Classical.or_iff_not_imp_left.mpr fun e => h i (Classical.byContradiction e)⟩

theorem fragment_iff (a : Prefix m) (x) :
    plain l.val (fragment a) x ↔ agrees (l.val.bits x) a := by
  simp only [fragment,plain_all,List.forall_mem_map,plain_sign,plain]
  exact ⟨fun g z h => Bool.eq_iff_iff.mpr (g z h),fun g z h => Bool.eq_iff_iff.mp (g z h)⟩

theorem obligation_iff (q : Need s.names m) :
    Required (plain l.val) (obligation t v q) ↔ target (t.problem d) v l q := by
  cases q with
  | point | goal => exact Iff.rfl
  | named a i => simp [obligation,Required,target,person,plain,Flat.problem,Local.rigid]
  | other b i => simp [obligation,Required,plain,available_iff,pattern_iff,target]; rfl

theorem extra_iff (z : Mode m) :
    ((∀ u ∈ filter t v used z, GCI l.val u) ∧ Required (plain l.val) (seek t v used z)) ↔
      extra (t.problem d) v used l z := by
  cases z <;> simp [filter,seek,GCI,Required,extra,available_iff,plain,permit_iff,fragment_iff]
  all_goals rfl

end ModalDL.Demand.Terms
