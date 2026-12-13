import Std

/-!
S5 with varying object domains, rigid names and local DL structure.

A state describes an ordinary interpretation of the translated laws. The
only observations used across worlds are names, diamond labels and the truth
of each translated operand. In particular no products, finite domains or
convexity of the ordinary logic are assumed. The oracle interface below
specifies the remaining local consistency tests.
-/

namespace ModalDL

abbrev Bits (m : Nat) := Fin m → Bool

structure Problem (n m : Nat) where
  State : Type u
  Obj : State → Type
  inhabited : ∀ s, Nonempty (Obj s)
  name : ∀ s, Fin n → Obj s
  bits : ∀ s, Obj s → Bits m
  body : ∀ s, Obj s → Fin m → Prop
  actual : State → Prop
  goal : State → Prop

variable {n m : Nat} {p : Problem n m}

/-- The accessible equivalence class is a single S5 cluster. An object may
be absent from some worlds. Each local domain embeds injectively, preserving
all local structure, including counts and self edges. -/
structure Cluster (p : Problem n m) where
  World : Type
  state : World → p.State
  ID : Type
  loc : ∀ w, p.Obj (state w) → ID
  injects : ∀ w x y, loc w x = loc w y → x = y
  rigid : ∀ w v a, loc w (p.name (state w) a) = loc v (p.name (state v) a)
  diamond : ∀ w x i, p.bits (state w) x i = true ↔
    ∃ v y, loc w x = loc v y ∧ p.body (state v) y i
  point : World
  here : p.actual (state point)
  witness : World
  there : p.goal (state witness)

namespace Cluster
variable (c : Cluster p)

/-- Negated possibility of a negated operand gives exactly the universal
reading over worlds where the object occurs. -/
theorem box (w : c.World) (x : p.Obj (c.state w)) (i : Fin m) :
    p.bits (c.state w) x i = false ↔
    ∀ v y, c.loc w x = c.loc v y → ¬p.body (c.state v) y i := by
  simp [← Bool.not_eq_true, c.diamond]

theorem same_bits (w v : c.World) (x : p.Obj (c.state w)) (y : p.Obj (c.state v))
    (e : c.loc w x = c.loc v y) : p.bits (c.state w) x = p.bits (c.state v) y := by
  funext i
  rw [Bool.eq_iff_iff, c.diamond, c.diamond, e]

theorem same_names (w v : c.World) (a b : Fin n)
    (e : p.name (c.state w) a = p.name (c.state w) b) :
    p.name (c.state v) a = p.name (c.state v) b := by
  apply c.injects v
  rw [c.rigid v w a, c.rigid v w b, e]

end Cluster

def Unnamed (p : Problem n m) (s : p.State) (x : p.Obj s) : Prop :=
  ∀ a, x ≠ p.name s a

structure Diagram (n m : Nat) where
  same : Fin n → Bits n
  fixed : Fin n → Bits m
  allowed : Bits m → Bool

/-- All of these conditions hold in one ordinary interpretation. The last
condition permits any subset of the allowed unnamed vectors in this world. -/
structure Admits (p : Problem n m) (d : Diagram n m) (s : p.State) : Prop where
  eq : ∀ a b, p.name s a = p.name s b ↔ d.same a b = true
  stable : ∀ a, p.bits s (p.name s a) = d.fixed a
  refl : ∀ x i, p.body s x i → p.bits s x i = true
  cover : ∀ x, Unnamed p s x → d.allowed (p.bits s x) = true

inductive Need (n m : Nat) where
  | point
  | goal
  | named (a : Fin n) (i : Fin m)
  | other (t : Bits m) (i : Fin m)

def Need.active (d : Diagram n m) : Need n m → Bool
  | .point | .goal => true
  | .named a i => d.fixed a i
  | .other t i => d.allowed t && t i

def Need.holds (p : Problem n m) (s : p.State) : Need n m → Prop
  | .point => p.actual s
  | .goal => p.goal s
  | .named a i => p.body s (p.name s a) i
  | .other t i => ∃ x, Unnamed p s x ∧ p.bits s x = t ∧ p.body s x i

def Supported (p : Problem n m) (d : Diagram n m) : Prop :=
  ∀ q : Need n m, q.active d = true → ∃ s, Admits p d s ∧ q.holds p s

namespace Cluster
variable (c : Cluster p)

noncomputable def diagram : Diagram n m := by
  classical
  exact {
    same := fun a b => decide (p.name (c.state c.point) a = p.name (c.state c.point) b)
    fixed := fun a => p.bits (c.state c.point) (p.name (c.state c.point) a)
    allowed := fun t => decide (∃ w x, Unnamed p (c.state w) x ∧ p.bits (c.state w) x = t)
  }

theorem admits (w : c.World) : Admits p c.diagram (c.state w) where
  eq a b := by
    simp only [diagram, decide_eq_true_iff]
    exact ⟨c.same_names w c.point a b, c.same_names c.point w a b⟩
  stable a := c.same_bits w c.point _ _ (c.rigid w c.point a)
  refl x i h := (c.diamond w x i).mpr ⟨w,x,rfl,h⟩
  cover x hx := by
    simp only [diagram, decide_eq_true_iff]
    exact ⟨w,x,hx,rfl⟩

theorem supports : Supported p c.diagram := by
  intro q h
  cases q with
  | point => exact ⟨_, c.admits c.point, c.here⟩
  | goal => exact ⟨_, c.admits c.witness, c.there⟩
  | named a i =>
    obtain ⟨v,y,e,body⟩ := (c.diamond c.point (p.name _ a) i).mp h
    have hy := c.injects v y _ (e.symm.trans (c.rigid c.point v a))
    subst y
    exact ⟨_, c.admits v, body⟩
  | other t i =>
    simp only [Need.active, Bool.and_eq_true, diagram, decide_eq_true_iff] at h
    obtain ⟨⟨w,x,hx,rfl⟩,bit⟩ := h
    obtain ⟨v,y,e,body⟩ := (c.diamond w x i).mp bit
    refine ⟨_, c.admits v, y, ?_, (c.same_bits w v x y e).symm, body⟩
    intro a ha
    apply hx a
    apply c.injects w
    rw [e, ha, c.rigid v w a]

end Cluster

namespace Diagram

variable (p : Problem.{0} n m) (d : Diagram n m)

/-- A template is a local interpretation satisfying the diagram. We can
use arbitrarily many copies. A copy changes just the addresses of unnamed
objects, via an injection on a common pool of addresses. -/
abbrev Template := {s : p.State // Admits p d s}
abbrev Address := (s : Template p d) × p.Obj s.val

structure Copy where
  base : Template p d
  move : Address p d → Address p d
  inj : ∀ a b, move a = move b → a = b

def original (s : Template p d) : Copy p d := ⟨s,id,fun _ _ h => h⟩

private noncomputable def swap {α : Type} (a b x : α) : α := by
  classical
  exact if x = a then b else if x = b then a else x

private theorem twice {α : Type} (a b x : α) : swap a b (swap a b x) = x := by
  by_cases h : x = a
  · subst x
    by_cases e : b = a <;> simp [swap,e]
  · by_cases e : x = b
    · subst x
      simp [swap,h]
    · simp [swap,h,e]

noncomputable def send (s : Template p d) (x : p.Obj s.val) (target : Address p d) : Copy p d where
  base := s
  move := swap ⟨s,x⟩ target
  inj a b h := by
    have := congrArg (swap ⟨s,x⟩ target) h
    simpa only [twice] using this

/-- Equal names are represented by the same set of names. Including the
bits in every ID prevents accidental identifications across different types. -/
structure Identifier where
  label : Bits m
  names : Fin n → Prop
  address : Option (Address p d)

variable {p d}
abbrev value (w : Copy p d) := w.base.val

noncomputable def place (w : Copy p d) (x : p.Obj (value w)) : Identifier p d := by
  classical
  exact ⟨p.bits _ x, fun a => x = p.name _ a,
    if Unnamed p _ x then some (w.move ⟨w.base,x⟩) else none⟩

theorem injects (w : Copy p d) (x y : p.Obj (value w)) (h : place w x = place w y) : x = y := by
  have eq : ∀ a, x = p.name _ a ↔ y = p.name _ a := fun a =>
    Iff.of_eq (congrFun (congrArg Identifier.names h) a)
  by_cases hx : Unnamed p _ x
  · have hy : Unnamed p _ y := fun a e => hx a ((eq a).mpr e)
    have ha := congrArg Identifier.address h
    simp only [place,hx,hy,if_true,Option.some.injEq] at ha
    exact eq_of_heq (Sigma.mk.inj (w.inj _ _ ha)).2
  · unfold Unnamed at hx
    obtain ⟨a,ha⟩ := Classical.not_forall.mp hx
    have e := Classical.byContradiction ha
    exact e.trans ((eq a).mp e).symm

theorem rigid (w v : Copy p d) (a : Fin n) :
    place w (p.name _ a) = place v (p.name _ a) := by
  have hn (u : Copy p d) : ¬Unnamed p (value u) (p.name _ a) := fun h => h a rfl
  have eq : (fun b => p.name (value w) a = p.name _ b) =
      (fun b => p.name (value v) a = p.name _ b) := by
    funext b
    exact propext ((w.base.property.eq a b).trans (v.base.property.eq a b).symm)
  simp only [place, hn, if_false, eq, value, w.base.property.stable, v.base.property.stable]

theorem move_to (w : Copy p d) (x : p.Obj (value w)) (s : Template p d) (y : p.Obj s.val)
    (hx : Unnamed p _ x) (hy : Unnamed p _ y) (bits : p.bits _ x = p.bits _ y) :
    place w x = place (send p d s y (w.move ⟨w.base,x⟩)) y := by
  have eq : (fun b => x = p.name _ b) = (fun b => y = p.name _ b) := by
    funext b
    exact propext (iff_of_false (hx b) (hy b))
  simp [place,send,value,hx,hy,eq,bits,swap]

end Diagram

namespace Diagram
variable {p : Problem.{0} n m} {d : Diagram n m}

theorem exact_bits (h : Supported p d) (w : Copy p d) (x : p.Obj (value w)) (i : Fin m) :
    p.bits _ x i = true ↔ ∃ v : Copy p d, ∃ y : p.Obj (value v),
      place w x = place v y ∧ p.body _ y i := by
  constructor
  · intro bit
    by_cases hx : Unnamed p _ x
    · have pick : Need.active d (.other (p.bits _ x) i) = true :=
        Bool.and_eq_true_iff.mpr ⟨w.base.property.cover x hx, bit⟩
      obtain ⟨s,hs,y,hy,e,body⟩ := h _ pick
      let t : Template p d := ⟨s,hs⟩
      exact ⟨send p d t y (w.move ⟨w.base,x⟩), y, move_to w x t y hx hy e.symm, body⟩
    · unfold Unnamed at hx
      obtain ⟨a,ha⟩ := Classical.not_forall.mp hx
      have e := Classical.byContradiction ha
      subst x
      have pick : Need.active d (.named a i) = true := by
        rw [Need.active, ← w.base.property.stable a]
        exact bit
      obtain ⟨s,hs,body⟩ := h _ pick
      let v := original p d ⟨s,hs⟩
      exact ⟨v, p.name s a, rigid w v a, body⟩
  · rintro ⟨v,y,e,body⟩
    have bits : p.bits _ x = p.bits _ y := congrArg Identifier.label e
    rw [bits]
    exact v.base.property.refl y i body

private theorem realizesSmall (h : Supported p d) : Nonempty (Cluster p) := by
  obtain ⟨s,hs,here⟩ := h .point rfl
  obtain ⟨t,ht,there⟩ := h .goal rfl
  exact ⟨{
    World := Copy p d
    state := value
    ID := Identifier p d
    loc := place
    injects := injects
    rigid := rigid
    diamond := exact_bits h
    point := original p d ⟨s,hs⟩
    here := here
    witness := original p d ⟨t,ht⟩
    there := there
  }⟩

end Diagram

/-- Select one local model per obligation. Inactive rows can reuse the
point. The local interpretation type may itself quantify over all small
object domains. Only this finite family is needed in the construction. -/
structure Samples (p : Problem n m) (d : Diagram n m) where
  state : Need n m → p.State
  fits : ∀ q, Admits p d (state q)
  realizes : ∀ q : Need n m, q.active d = true → q.holds p (state q)

namespace Samples
variable {d : Diagram n m}

theorem exists_iff : Nonempty (Samples p d) ↔ Supported p d := by
  constructor
  · rintro ⟨s⟩ q h
    exact ⟨_,s.fits q,s.realizes q h⟩
  · intro good
    have pick (q : Need n m) : ∃ s, Admits p d s ∧ (q.active d = true → q.holds p s) := by
      by_cases h : q.active d = true
      · obtain ⟨s,a,b⟩ := good q h
        exact ⟨s,a,fun _ => b⟩
      · obtain ⟨s,a,_⟩ := good .point rfl
        exact ⟨s,a,fun e => (h e).elim⟩
    exact ⟨⟨fun q => Classical.choose (pick q),fun q => (Classical.choose_spec (pick q)).1,
      fun q => (Classical.choose_spec (pick q)).2⟩⟩

def small (f : Samples p d) : Problem.{0} n m where
  State := Need n m
  Obj := fun q => p.Obj (f.state q)
  inhabited := fun q => p.inhabited (f.state q)
  name := fun q => p.name (f.state q)
  bits := fun q => p.bits (f.state q)
  body := fun q => p.body (f.state q)
  actual := fun q => p.actual (f.state q)
  goal := fun q => p.goal (f.state q)

theorem supported (f : Samples p d) : Supported f.small d := by
  intro q act
  have g := f.fits q
  refine ⟨q,⟨g.eq,g.stable,g.refl,g.cover⟩,?_⟩
  cases q <;> exact f.realizes _ act

def lift (f : Samples p d) (c : Cluster f.small) : Cluster p where
  World := c.World
  state := fun w => f.state (c.state w)
  ID := c.ID
  loc := c.loc
  injects := c.injects
  rigid := c.rigid
  diamond := c.diamond
  point := c.point
  here := c.here
  witness := c.witness
  there := c.there

end Samples

theorem Diagram.realizes {d : Diagram n m} (h : Supported p d) : Nonempty (Cluster p) := by
  obtain ⟨s⟩ := Samples.exists_iff.mpr h
  obtain ⟨c⟩ := Diagram.realizesSmall s.supported
  exact ⟨s.lift c⟩

theorem cluster_iff : Nonempty (Cluster p) ↔ ∃ d, Supported p d := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.diagram, c.supports⟩
  · rintro ⟨d,h⟩
    exact Diagram.realizes h

end ModalDL

namespace ModalDL

/-! A finite reference decision procedure. Its exhaustive search is a
specification for the implementation, which prunes partial diagrams and
generates unnamed vectors on demand. -/

variable {n m : Nat} {p : Problem n m}

def tables {α β : Type} [DecidableEq α] (z : β) (values : List β) :
    List α → List (α → β)
  | [] => [fun _ => z]
  | i :: tail => (tables z values tail).flatMap fun f =>
      values.map (fun b x => if x = i then b else f x)

theorem complete_tables {α β : Type} [DecidableEq α] (z : β)
    (values : List β) (hv : ∀ y, y ∈ values) (indices : List α) (hi : ∀ x, x ∈ indices)
    (f : α → β) : f ∈ tables z values indices := by
  have aux (xs : List α) : ∃ g ∈ tables z values xs, ∀ x ∈ xs, g x = f x := by
    induction xs with
    | nil => exact ⟨_, List.mem_singleton_self _, by simp⟩
    | cons i xs ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨_, List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f i,hv _,rfl⟩⟩, ?_⟩
      intro x hx
      by_cases h : x = i
      · simp [h]
      · simp [h,e x ((List.mem_cons.mp hx).resolve_left h)]
  obtain ⟨g,hg,e⟩ := aux indices
  have : g = f := funext fun x => e x (hi x)
  exact this ▸ hg

private theorem indices (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩

def vectors (m : Nat) : List (Bits m) := tables false [false,true] (List.finRange m)

theorem mem_vectors (x : Bits m) : x ∈ vectors m :=
  complete_tables false [false,true] (by intro b; cases b <;> simp) _ indices x

local instance : DecidableEq (Bits m) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext,fun e i => congrFun e i⟩

def diagrams (n m : Nat) : List (Diagram n m) :=
  (tables (fun _ => false) (vectors n) (List.finRange n)).flatMap fun eq =>
  (tables (fun _ => false) (vectors m) (List.finRange n)).flatMap fun labels =>
  (tables false [false,true] (vectors m)).map fun allowed => ⟨eq,labels,allowed⟩

theorem mem_diagrams (d : Diagram n m) : d ∈ diagrams n m := by
  exact List.mem_flatMap.mpr ⟨d.same, complete_tables _ _ mem_vectors _ indices _,
    List.mem_flatMap.mpr ⟨d.fixed, complete_tables _ _ mem_vectors _ indices _,
    List.mem_map.mpr ⟨d.allowed, complete_tables _ [false,true] (by intro b; cases b <;> simp)
      _ mem_vectors _, rfl⟩⟩⟩

def needs (n m : Nat) : List (Need n m) :=
  [.point, .goal] ++
    (List.finRange n).flatMap (fun a => (List.finRange m).map (.named a)) ++
    (vectors m).flatMap (fun v => (List.finRange m).map (.other v))

theorem mem_needs (q : Need n m) : q ∈ needs n m := by
  cases q <;> simp [needs,indices,mem_vectors]

abbrev Oracle (n m : Nat) := Diagram n m → Need n m → Bool

def Correct (p : Problem n m) (oracle : Oracle n m) : Prop :=
  ∀ d q, oracle d q = true ↔ ∃ s, Admits p d s ∧ Need.holds p s q

def search (oracle : Oracle n m) : Bool :=
  (diagrams n m).any fun d => (needs n m).all fun q => !q.active d || oracle d q

/-- Decidability relative to ordinary consistency for the finite local tests.
No restriction on the number of worlds or local domain sizes is imposed. -/
theorem search_correct {oracle : Oracle n m} (ok : Correct p oracle) :
    search oracle = true ↔ Nonempty (Cluster p) := by
  rw [cluster_iff, search, List.any_eq_true]
  constructor
  · rintro ⟨d,_,h⟩
    refine ⟨d,fun q hq => (ok d q).mp ?_⟩
    simpa [hq] using List.all_eq_true.mp h q (mem_needs q)
  · rintro ⟨d,h⟩
    refine ⟨d,mem_diagrams d, List.all_eq_true.mpr ?_⟩
    intro q _
    cases e : q.active d with
    | false => simp
    | true => simp [(ok d q).mpr (h q e)]


/-! ## Counting tests and eliminating unsupported vectors

The complete table of allowed vectors need not be enumerated. Fix the
rigid choices. A failed witness for an unnamed vector excludes it in
every smaller solution. The names, point and goal have no such escape. -/
namespace Elimination

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (b : Nat) (h : ∀ a, (f a).length = b) :
    (xs.flatMap f).length = xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

private theorem tables_length {α β : Type} [DecidableEq α] (z : β)
    (values : List β) (indices : List α) :
    (tables z values indices).length = values.length ^ indices.length := by
  induction indices with
  | nil => simp [tables]
  | cons i tail ih =>
    rw [tables, flat_length _ _ values.length (by intro a; simp), ih]
    simp [Nat.pow_succ]

theorem vectors_length (m : Nat) : (vectors m).length = 2^m := by
  simp [vectors,tables_length]

theorem needs_length (n m : Nat) : (needs n m).length = 2 + n*m + 2^m*m := by
  simp only [needs,List.length_append]
  rw [flat_length _ _ m (by intro a; simp), flat_length _ _ m (by intro a; simp)]
  simp [vectors_length]

theorem diagrams_length (n m : Nat) : (diagrams n m).length = 2^(n*n + m*n + 2^m) := by
  unfold diagrams
  rw [flat_length _ _ (2^(m*n) * 2^(2^m)) (by
    intro eq
    rw [flat_length _ _ (2^(2^m)) (by intro a; simp [tables_length,vectors_length])]
    simp [tables_length,vectors_length,Nat.pow_mul])]
  simp [tables_length,vectors_length,Nat.pow_mul,Nat.pow_add,Nat.mul_assoc]

/-- Only rigid choices. The allowed list will be supplied separately. -/
def plans (n m : Nat) : List (Diagram n m) :=
  (tables (fun _ => false) (vectors n) (List.finRange n)).flatMap fun eq =>
  (tables (fun _ => false) (vectors m) (List.finRange n)).map fun labels =>
    ⟨eq,labels,fun _ => true⟩

theorem plans_length (n m : Nat) : (plans n m).length = 2^(n*n + m*n) := by
  unfold plans
  rw [flat_length _ _ (2^(m*n)) (by intro a; simp [tables_length,vectors_length,Nat.pow_mul])]
  simp [tables_length,vectors_length,Nat.pow_mul,Nat.pow_add]

private theorem mem_plans (d : Diagram n m) :
    { d with allowed := fun _ => true } ∈ plans n m := by
  exact List.mem_flatMap.mpr ⟨d.same, complete_tables _ _ mem_vectors _ indices _,
    List.mem_map.mpr ⟨d.fixed, complete_tables _ _ mem_vectors _ indices _,rfl⟩⟩

/-- The first failed obligation and the actual number of oracle calls. -/
def scan (oracle : Oracle n m) (d : Diagram n m) :
    List (Need n m) → Option (Need n m) × Nat
  | [] => (none,0)
  | q :: qs =>
    if q.active d then
      if oracle d q then
        let r := scan oracle d qs
        (r.1,r.2 + 1)
      else (some q,1)
    else scan oracle d qs

theorem scan_bound (oracle : Oracle n m) (d : Diagram n m) (qs : List (Need n m)) :
    (scan oracle d qs).2 ≤ qs.length := by
  induction qs with
  | nil => simp [scan]
  | cons q qs ih =>
    simp only [scan,List.length_cons]
    split
    · split <;> simp [ih]
    · exact Nat.le_succ_of_le ih

private theorem first_failure (oracle : Oracle n m) (d : Diagram n m) (qs : List (Need n m)) :
    (scan oracle d qs).1 = qs.find? (fun q => q.active d && !oracle d q) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : q.active d <;> cases e : oracle d q <;> simp [scan,h,e,ih,List.find?]

private def restrict (d : Diagram n m) (xs : List (Bits m)) : Diagram n m :=
  { d with allowed := fun t => decide (t ∈ xs) }

private def feasible (p : Problem n m) (d : Diagram n m) (xs : List (Bits m)) : Prop :=
  ∃ mask : Bits m → Bool, (∀ t, mask t = true → t ∈ xs) ∧ Supported p {d with allowed := mask}

private theorem inactive {oracle : Oracle n m} (ok : Correct p oracle)
    {d : Diagram n m} {xs : List (Bits m)} {q : Need n m}
    (miss : oracle (restrict d xs) q = false) {mask : Bits m → Bool}
    (subset : ∀ t, mask t = true → t ∈ xs)
    (good : Supported p {d with allowed := mask}) :
    q.active {d with allowed := mask} ≠ true := by
  intro active
  obtain ⟨s,ad,answer⟩ := good q active
  have lift : Admits p (restrict d xs) s :=
    ⟨ad.eq,ad.stable,ad.refl,fun x hx => decide_eq_true (subset _ (ad.cover x hx))⟩
  exact Bool.false_ne_true (miss.symm.trans ((ok _ _).mpr ⟨s,lift,answer⟩))

/-- Delete one vector at a time. Each pass checks at most one copy
of the list of obligations. Fuel counts the remaining passes. -/
def solve (oracle : Oracle n m) (d : Diagram n m) :
    Nat → List (Bits m) → Bool × Nat
  | 0, _ => (false,0)
  | fuel + 1, xs =>
    let r := scan oracle (restrict d xs) (needs n m)
    match r.1 with
    | none => (true,r.2)
    | some (.other t _) =>
      let next := solve oracle d fuel (xs.erase t)
      (next.1,r.2 + next.2)
    | some _ => (false,r.2)

theorem solve_bound (oracle : Oracle n m) (d : Diagram n m) (fuel : Nat) (xs : List (Bits m)) :
    (solve oracle d fuel xs).2 ≤ fuel * (needs n m).length := by
  induction fuel generalizing xs with
  | zero => simp [solve]
  | succ fuel ih =>
    have short := scan_bound oracle (restrict d xs) (needs n m)
    rw [solve,Nat.succ_mul,Nat.add_comm]
    dsimp only
    split
    · exact Nat.le_add_right_of_le short
    · exact Nat.add_le_add short (ih _)
    · exact Nat.le_add_right_of_le short

theorem solve_correct {oracle : Oracle n m} (ok : Correct p oracle)
    (d : Diagram n m) (fuel : Nat) (xs : List (Bits m)) (enough : xs.length < fuel) :
    (solve oracle d fuel xs).1 = true ↔ feasible p d xs := by
  induction fuel generalizing xs with
  | zero => omega
  | succ fuel ih =>
    rw [solve]
    dsimp only
    rw [first_failure]
    cases e : (needs n m).find? (fun q => q.active (restrict d xs) && !oracle (restrict d xs) q) with
    | none =>
      refine ⟨fun _ => ⟨fun t => decide (t ∈ xs),fun _ h => of_decide_eq_true h,?_⟩,fun _ => rfl⟩
      intro q active
      apply (ok (restrict d xs) q).mp
      have h := List.find?_eq_none.mp e q (mem_needs q)
      change q.active (restrict d xs) = true at active
      simpa [active] using h
    | some q =>
      have h := List.find?_some e
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨active,miss⟩ := h
      cases q with
      | point | goal | named =>
        refine ⟨fun h => False.elim (Bool.false_ne_true h),?_⟩
        rintro ⟨mask,sub,good⟩
        exact False.elim (inactive ok miss sub good active)
      | other t i =>
        simp only [Need.active,restrict,Bool.and_eq_true,decide_eq_true_eq] at active
        have shorter : (xs.erase t).length < fuel := by
          rw [List.length_erase_of_mem active.1]
          have : 0 < xs.length := List.length_pos_of_mem active.1
          omega
        apply (ih _ shorter).trans
        constructor
        · rintro ⟨mask,sub,good⟩
          exact ⟨mask,fun u hu => List.mem_of_mem_erase (sub u hu),good⟩
        · rintro ⟨mask,sub,good⟩
          refine ⟨mask,?_,good⟩
          intro u hu
          have ne : u ≠ t := by
            rintro rfl
            apply inactive ok miss sub good
            simp [Need.active,hu,active.2]
          exact (List.mem_erase_of_ne ne).mpr (sub u hu)

def run (oracle : Oracle n m) : List (Bool × Nat) :=
  (plans n m).map fun d => solve oracle d (2^m+1) (vectors m)

theorem run_correct {oracle : Oracle n m} (ok : Correct p oracle) :
    (run oracle).any Prod.fst = true ↔ Nonempty (Cluster p) := by
  rw [cluster_iff,run,List.any_eq_true]
  have enough : (vectors m).length < 2^m+1 := by simp [vectors_length]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨mask,_,good⟩ := (solve_correct ok d _ _ enough).mp h
    exact ⟨_,good⟩
  · rintro ⟨d,good⟩
    refine ⟨_,List.mem_map.mpr ⟨_,mem_plans d,rfl⟩,?_⟩
    exact (solve_correct ok _ _ _ enough).mpr ⟨d.allowed,fun t _ => mem_vectors t,good⟩

private theorem sum_bound {α : Type} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ a, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

/-- A singly exponential deterministic bound, counting repetitions even
when a successful rigid plan could have terminated the whole search. -/
theorem run_bound (oracle : Oracle n m) :
    ((run oracle).map Prod.snd).sum ≤
      2^(n*n + m*n) * ((2^m+1) * (2 + n*m + 2^m*m)) := by
  rw [run,List.map_map,← plans_length,← needs_length]
  exact sum_bound _ _ _ (fun d => solve_bound oracle d _ _)


end Elimination
end ModalDL

namespace ModalDL.Counterpart

/-! The direct reduction uses one equivalence role. A permutation inside
its equivalence classes can send a particular object to any counterpart.
Since the permutation is bijective, local number restrictions survive. -/

structure Frame where
  Obj : Type
  rel : Obj → Obj → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

structure World (f : Frame) where
  move : f.Obj → f.Obj
  within : ∀ x, f.rel x (move x)
  injects : ∀ x y, move x = move y → x = y
  onto : ∀ y, ∃ x, move x = y

variable {f : Frame}

def actual (f : Frame) : World f := ⟨id,f.refl,fun _ _ h => h,fun y => ⟨y,rfl⟩⟩

theorem realize {x y : f.Obj} (e : f.rel x y) : ∃ v : World f, v.move x = y := by
  refine ⟨⟨Diagram.swap x y, ?_, ?_, fun z => ⟨_, Diagram.twice x y z⟩⟩, by simp [Diagram.swap]⟩
  · intro z
    by_cases h : z = x
    · simpa [Diagram.swap,h] using e
    · by_cases g : z = y
      · subst z
        simpa [Diagram.swap,h] using f.symm e
      · simpa [Diagram.swap,h,g] using f.refl z
  · intro a b h
    simpa only [Diagram.twice] using congrArg (Diagram.swap x y) h

theorem diamond (w : World f) (x : f.Obj) (body : f.Obj → Prop) :
    (∃ v : World f, body (v.move x)) ↔ ∃ y, f.rel (w.move x) y ∧ body y := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨_, f.trans (f.symm (w.within x)) (v.within x), h⟩
  · rintro ⟨y,e,h⟩
    obtain ⟨v,eq⟩ := realize (f.trans (w.within x) e)
    exact ⟨v,by rw [eq]; exact h⟩

theorem box (w : World f) (x : f.Obj) (body : f.Obj → Prop) :
    (∀ v : World f, body (v.move x)) ↔ ∀ y, f.rel (w.move x) y → body y := by
  constructor
  · intro h y e
    obtain ⟨v,eq⟩ := realize (f.trans (w.within x) e)
    exact eq ▸ h v
  · exact fun h v => h _ (f.trans (f.symm (w.within x)) (v.within x))

def atLeast {α : Type} (n : Nat) (P : α → Prop) : Prop :=
  ∃ xs : Fin n → α, (∀ i, P (xs i)) ∧ ∀ i j, xs i = xs j → i = j

theorem count (w : World f) (n : Nat) (P : f.Obj → Prop) :
    atLeast n (fun x => P (w.move x)) ↔ atLeast n P := by
  constructor
  · rintro ⟨xs,h,e⟩
    exact ⟨fun i => w.move (xs i), h, fun i j eq => e i j (w.injects _ _ eq)⟩
  · rintro ⟨xs,h,e⟩
    let ys := fun i => Classical.choose (w.onto (xs i))
    have eq : ∀ i, w.move (ys i) = xs i := fun i => Classical.choose_spec (w.onto (xs i))
    refine ⟨ys,fun i => ?_,fun i j same => e i j ?_⟩
    · change P (w.move (ys i))
      rw [eq]
      exact h i
    · rw [← eq, ← eq j, same]

end ModalDL.Counterpart
