import ModalDL.Automaton.Matrix

/-! Two reachability tables suffice for the role checks. The first
contains the unit paths of the original grammar. In the second graph
there is an edge from every letter of a production to its head, and
a pair of edges between the two orientations of each role. -/
namespace ModalDL.Validation
open DL Roles Regex
variable {A : Type}

abbrev Table (A : Type) := List (A × A)

def dependencies (g : Grammar A) (inv : A → A) : Grammar A :=
  ⟨g.alphabet,g.includes,g.alphabet.map (fun a => (inv a,[a])) ++
    g.rules.flatMap (fun z => z.2.map fun a => (z.1,[a]))⟩

variable (g : Grammar A) (inv : A → A)

theorem dependency (a b) : (dependencies g inv).rule b [a] ↔
    b=inv a ∨ ∃ w, g.rule b w ∧ a ∈ w := by
  simp only [Grammar.rule,dependencies,List.mem_append,List.mem_map,Prod.mk.injEq,
    List.cons.injEq,and_true,List.mem_flatMap,Prod.exists]
  constructor
  · rintro (⟨x,_,rfl,e⟩|⟨z,w,h,x,hx,rfl,e⟩)
    · subst x; exact .inl rfl
    · subst x; exact .inr ⟨w,h,hx⟩
  · rintro (rfl|⟨w,h,q⟩)
    · exact .inl ⟨a,g.includes _,rfl,rfl⟩
    · exact .inr ⟨b,w,h,a,q,rfl,rfl⟩

abbrev Below (a b : A) := Up (dependencies g inv).rule a b

theorem inverse (a) : Below g inv a (inv a) :=
  .next (.refl a) ((dependency ..).mpr (.inl rfl))

theorem from_body {a b w} (h : g.rule b w) (e : a ∈ w) : Below g inv a b :=
  .next (.refl a) ((dependency ..).mpr (.inr ⟨w,h,e⟩))

theorem inverse_back (i : ∀ x, inv (inv x)=x) (a) : Below g inv (inv a) a := by
  simpa only [i] using inverse g inv (inv a)

variable [DecidableEq A]

/-- Materialize each new table once, using the preceding table for
all membership tests at this step. -/
def matrix : List A → Table A
  | [] => Emit.matrix g []
  | a::xs =>
    let t := matrix xs
    (Emit.product g.alphabet).filter fun z =>
      t.contains z || (t.contains (z.1,a) && t.contains (a,z.2))

theorem matrix_eq (xs) : matrix g xs = Emit.matrix g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [matrix,ih]
    apply congrArg (fun p => List.filter p (Emit.product g.alphabet))
    funext z
    rcases z with ⟨x,y⟩
    simp only [Emit.matrix_entry,Grammar.via]

def paths := matrix g g.alphabet

theorem entry (a b) : (paths g).contains (a,b) = true ↔ Up g.rule a b := by
  rw [paths,matrix_eq,Emit.matrix_entry,g.via_iff]

def both (t : Table A) (a b : A) := t.contains (a,b) && t.contains (b,a)

theorem mutual_path (a b) : both (paths g) a b = true ↔ Same g.rule a b := by
  simp only [both,Bool.and_eq_true,entry,Same]

end ModalDL.Validation
