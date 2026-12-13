import ModalDL.Ordinary

/-! Local tests for on-demand support. An obligation for an anonymous
vector may be discharged by an occurrence with no outstanding positive
bits of its own. During the preliminary relaxation, even occurrences of
names are treated as anonymous. -/
namespace ModalDL.Demand
open DL
variable {n m : Nat} {p : Problem n m}

inductive Choice (n m : Nat)
  | label (a : Fin n) (i : Fin m)
  | same (a b : Fin n)
deriving DecidableEq

def observed (p : Problem n m) (s : p.State) : Choice n m → Prop
  | .label a i => p.bits s (p.name s a) i = true
  | .same a b => p.name s a = p.name s b

structure Plan (n m : Nat) where
  pin : Bool
  facts : List (Choice n m × Bool)
  witnesses : List (Fin n × Fin m)

variable (p : Problem n m) (v : Plan n m)

def free (s : p.State) (x : p.Obj s) := v.pin = true → Unnamed p s x

def self (s : p.State) (x : p.Obj s) :=
  ∀ i, p.bits s x i = true → p.body s x i

def base (s : p.State) :=
  (∀ c ∈ v.facts, observed p s c.1 ↔ c.2=true) ∧
  (∀ x i, p.body s x i → p.bits s x i = true)

def target (s : p.State) : Need n m → Prop
  | .point => p.actual s
  | .goal => p.goal s
  | .named a i => p.body s (p.name s a) i
  | .other t i => ∃ x, free p v s x ∧ p.bits s x = t ∧ p.body s x i

abbrev Family (m : Nat) := Bits m → Prop
abbrev Types (m : Nat) := List (Bits m)

def roots := [Need.point, .goal] ++ v.witnesses.map (fun z => .named z.1 z.2)

@[simp] theorem point_mem : .point ∈ roots v := by simp [roots]
@[simp] theorem goal_mem : .goal ∈ roots v := by simp [roots]
@[simp] theorem named_mem (a i) : .named a i ∈ roots v ↔ (a,i) ∈ v.witnesses := by
  simp [roots,List.mem_map]
@[simp] theorem other_mem (t i) : .other t i ∉ roots v := by simp [roots]

def valid (X : Family m) (q : Need n m) :=
  ∃ s, base p v s ∧ target p v s q ∧ ∀ x, free p v s x → X (p.bits s x)

def Solution (X : Family m) :=
  (∀ q ∈ roots v, valid p v X q) ∧
  (∀ t, X t → ∀ i, t i = true → valid p v X (.other t i))

def Possible (pool : Types m) :=
  ∃ X : Family m, Solution p v X ∧ ∀ t, X t → t ∈ pool

def active (used : Types m) : Need n m → Prop
  | .other t i => t ∈ used ∧ t i = true
  | q => q ∈ roots v

def within (pool : Types m) (s : p.State) := ∀ x, free p v s x → p.bits s x ∈ pool
def localOK (used : Types m) (s : p.State) (x : p.Obj s) :=
  p.bits s x ∈ used ∨ self p s x
def covered (used : Types m) (s : p.State) :=
  ∀ x, free p v s x → localOK p used s x

abbrev Prefix (m : Nat) := List (Fin m × Bool)
def agrees (t : Bits m) (a : Prefix m) := ∀ z ∈ a, t z.1 = z.2

inductive Mode (m : Nat)
  | broad
  | narrow
  | probe (a : Prefix m)

def extra (used : Types m) (s : p.State) : Mode m → Prop
  | .broad => True
  | .narrow => covered p v used s
  | .probe a => ∃ x, free p v s x ∧ ¬localOK p used s x ∧ agrees (p.bits s x) a

def feasible (pool used : Types m) (q : Need n m) (z : Mode m) :=
  ∃ s, base p v s ∧ target p v s q ∧ within p v pool s ∧ extra p v used s z

abbrev Check (n m : Nat) := Plan n m → Types m → Types m → Need n m → Mode m → Bool

def Correct (check : Check n m) := ∀ v pool used q z,
  check v pool used q z = true ↔ feasible p v pool used q z

variable {p v} {pool used : Types m} {q : Need n m}

theorem narrow_mono {more : Types m} (h : feasible p v pool used q .narrow)
    (g : ∀ t ∈ used, t ∈ more) : feasible p v pool more q .narrow := by
  obtain ⟨s,a,b,c,k⟩ := h
  refine ⟨s,a,b,c,fun x hx => ?_⟩
  exact (k x hx).imp (g _) id

/-- Successful restricted tests give a support family. Include all
free occurrences in such worlds. A vector outside the selected list
can use the same world for every one of its witnesses. -/
theorem finish (h : ∀ q, active v used q → feasible p v pool used q .narrow) :
    Possible p v pool := by
  let X : Family m := fun t => ∃ s, base p v s ∧ within p v pool s ∧ covered p v used s ∧
    ∃ x, free p v s x ∧ p.bits s x=t
  have use (q) (hq : active v used q) : valid p v X q := by
    obtain ⟨s,b,k,f,g⟩ := h q hq
    exact ⟨s,b,k,fun x hx => ⟨s,b,f,g,x,hx,rfl⟩⟩
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro q hq
    apply use
    cases q <;> first | exact hq | exact (other_mem _ _ _ hq).elim
  · rintro t ⟨s,a,b,c,x,g,rfl⟩ i hi
    rcases c x g with k|k
    · exact use _ ⟨k,hi⟩
    · exact ⟨s,a,⟨x,g,rfl,k i hi⟩,fun y hy => ⟨s,a,b,c,y,hy,rfl⟩⟩
  · rintro _ ⟨s,_,f,_,x,hx,rfl⟩
    exact f x hx

end ModalDL.Demand
