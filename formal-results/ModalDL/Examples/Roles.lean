import ModalDL.Validation.Classification

/-! The two role hierarchies in the plugin integration test. The
alternating cycle and the two permitted recursions have the same
signature. Only the axioms change. -/
namespace ModalDL.Examples.Roles
open DL OWL Validation
def s : Sig := ⟨0,0,6,0⟩
def a : Role s := .fwd ⟨0,by decide⟩
def b : Role s := .fwd ⟨1,by decide⟩
def c : Role s := .fwd ⟨2,by decide⟩
def d : Role s := .fwd ⟨3,by decide⟩
def p : Role s := .fwd ⟨4,by decide⟩
def q : Role s := .fwd ⟨5,by decide⟩

def cycle : Document s :=
  ⟨[.chain [p] a,.chain [q] b,.chain [c,b,c] p,.chain [a,d] q],[]⟩

def recursive : Document s :=
  ⟨[.chain [c,a] a,.chain [a,d] a],[]⟩

def symmetric : Document s := ⟨[.symmetric a],[]⟩
def transitive : Document s := ⟨[.transitive a],[]⟩
def count : Ask s := .satisfiability (.possible (.necessary (.card .exact 2 a (.atom 0))))

open ModalDL.Roles

theorem strict {A : Type} {R : Rules A} {r : A → Nat} {x y : A} {w}
    (h : Shape R r y w) (v : x ∈ w) (e : ¬Same R x y) : r x < r y := by
  cases h with
  | strict z => exact z x v
  | left t l =>
    rcases List.mem_cons.mp v with rfl|m
    · exact (e t).elim
    · exact l _ m
  | right t l =>
    rcases List.mem_append.mp v with m|m
    · exact l _ m
    · obtain rfl := List.mem_singleton.mp m
      exact (e t).elim
  | trans u k =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl
    · exact (e u).elim
    · exact (e k).elim

def R := source (cycle.laws.flatMap Law.roles)

theorem separate {x y : Role s} (e : x≠y) (g : ∀ u, ¬R y [u]) : ¬Same R x y := by
  intro h
  cases h.1 with
  | refl => exact e rfl
  | next _ u => exact g _ u

theorem impossible : ¬ Regular Role.inv R := by
  rintro ⟨r,h⟩
  have pa : R a [p] := ⟨_,List.mem_cons_self ..,.inl ⟨rfl,rfl⟩⟩
  have qb : R b [q] := ⟨.incl [q] b,by simp [cycle,Law.roles],.inl ⟨rfl,rfl⟩⟩
  have bp : R p [c,b,c] := ⟨.incl [c,b,c] p,by simp [cycle,Law.roles],.inl ⟨rfl,rfl⟩⟩
  have aq : R q [a,d] := ⟨.incl [a,d] q,by simp [cycle,Law.roles],.inl ⟨rfl,rfl⟩⟩
  have t : ¬Same R b p := separate (by decide)
    (by simp [R,source,cycle,Law.roles,fromLaw,Orient,backwards,a,b,p,q,Role.inv] <;> decide)
  have u : ¬Same R a q := separate (by decide)
    (by simp [R,source,cycle,Law.roles,fromLaw,Orient,backwards,a,b,p,q,Role.inv] <;> decide)
  have := h.unit p a pa
  have := h.unit q b qb
  have := strict (h.form _ _ bp) (by simp) t
  have := strict (h.form _ _ aq) (by simp) u
  omega

theorem rejected : check cycle .consistency = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,g⟩ := (check_iff ..).mp h
  exact impossible g.regular

def level : Role s → Nat
  | .fwd i | .rev i => if i.val=0 then 1 else 0
  | _ => 0

theorem accepted : check recursive .consistency = true := by
  apply (check_iff ..).mpr
  refine ⟨fun _ => False,?_,?_,?_⟩
  · apply base_of_respects (p:=level)
    · intro r; cases r <;> rfl
    · exact fun _ => Iff.rfl
    · exact id
    · exact id
    · simp [recursive,Law.roles,legal]
    · intro r w k
      simp [source,recursive,Law.roles,fromLaw,Orient,backwards,a,Role.inv] at k
      rcases k with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;>
        refine ⟨by simp,?_,False.elim⟩
      · exact .right (w:=[c]) ⟨.refl _,.refl _⟩ (by simp [Lower]; decide)
      · exact .left ⟨.refl _,.refl _⟩ (by simp [Lower]; decide)
      · exact .left ⟨.refl _,.refl _⟩ (by simp [Lower]; decide)
      · exact .right (w:=[d.inv]) ⟨.refl _,.refl _⟩ (by simp [Lower]; decide)
  · simp [recursive,Law.simple]
  · simp [recursive,Ask.roots,Ask.operands,Document.roots,Law.roots,OWL.pool]

def file (o : Document s) : InputFile := ⟨.num 0,s,o,none⟩

/-- The empty matrix is a legitimate result. Reject the alternating
cycle even though it also has no named classes. -/
theorem empty (engine : Time.Search) (mode) :
    Solver.classify engine (file cycle) mode=none ∧
    Solver.classify engine (file recursive) mode=some (.num 0) := by
  have e : test cycle cycle.roots=false := by
    simpa [check,Ask.roots,Ask.operands] using rejected
  have z : test recursive recursive.roots=true := by
    simpa [check,Ask.roots,Ask.operands] using accepted
  simp only [Solver.classify,file,e,z,Bool.false_eq_true,if_false,if_true]
  exact ⟨trivial,rfl⟩

#guard !check cycle .consistency
#guard check recursive .consistency
#guard check symmetric count
#guard check transitive .consistency
#guard !check transitive count

end ModalDL.Examples.Roles
