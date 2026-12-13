import ModalDL.Presence.Hierarchy
import ModalDL.Data.Criterion

/-! Finite-control combined-complexity tables for actual-world names,
including promises, restricted role families and full classification.
The input level describes the presence of a supplied bank. The time
level can be smaller when the bank can be built in polynomial time. -/
namespace ModalDL.Presence
open Time DL OWL Decision FunctionProblem Reduction
variable {P Q : Short.Family} {d e : Directories} {l t : Level}

def Bounds (P : Short.Family) (d : Directories) (l t : Level) :=
  Results.Table t (decision P d l false) (hierarchy P d l false) ∧
  Results.Promised t (decision P d l true) (hierarchy P d l true)

private theorem transfer
    (high : ∀ b k, Member t (witness P d l b k))
    (contains : ∀ s (o : Document s), Q s o → P s (persist o))
    (low : ∀ b k, (b=true → k≠.consistency) → Hard t (internal Q d l b k))
    (hard : ∀ b, ParallelHard t (AllClasses.full d (baseProfile Q d l b))) :
    Bounds P d l t := by
  have dec (b k) (skip : b=true → k≠.consistency) :
      Transducer.complete t (witness P d l b k) :=
    Transducer.complete_iff.mp ⟨high b k,(low b k skip).push (recover k contains)⟩
  have mat (b) : Transducer.fpComplete t (hierarchy P d l b) :=
    Transducer.fp_iff.mp ⟨Reduction.parallel (high b .subclass),
      (hard b).push (hierarchy_lower contains)⟩
  exact ⟨⟨dec false .consistency (by simp),dec false .satisfiability (by simp),
    dec false .instanceOf (by simp),dec false .subclass (by simp),mat false⟩,
    ⟨dec true .satisfiability (by simp),dec true .instanceOf (by simp),
    dec true .subclass (by simp),mat true⟩⟩

private theorem upper (a : Member .single (Certificate.capacity (interpretation e)))
    (agree : ∀ s (o : Document s), P s o →
      ∀ (q : Ask s) u, Outer.answer (compile o) (d u) q ↔ Outer.answer (compile o) (e u) q)
    (l : Level) (b : Bool) (k : Kind) : Member l (witness P d l b k) :=
  (ordinary_bounds a l).upper.pull ((general k agree).trans (Outer.upper ..))

private theorem regular (high : ∀ b k, Member l (witness P d l b k))
    (inclusion : ∀ s (o : Document s), s.props=0 → P s (persist o)) : Bounds P d l l :=
  transfer (Q:=objectOnly) high inclusion
    (fun b k h => (ObjectOnly.witnesses d l b k h).2)
    (fun b => (AllClasses.objects d l b).2)

theorem combined (d : Directories)
    (a : Transducer.member .single (Certificate.capacity (interpretation d))) (l : Level) :
    Bounds unrestricted d l l :=
  regular (upper (Transducer.membership.mpr a) (fun _ _ _ _ _ => Iff.rfl) l)
    (fun _ _ _ => trivial)

theorem objects (d : Directories) (l : Level) : Bounds objectOnly d l l :=
  regular (upper Numeric.directory_member (fun _ _ h q _ => Outer.objects h _ q _ _) l)
    (fun _ _ => id)

private theorem small (p : Short.Presentation P)
    (high : ∀ b k, Member .single (witness P d .single b k)) : Bounds P d .double .single := by
  have z := Short.object_only AllClasses.basic_present d
  apply transfer (Q:=Short.objects AllClasses.basic) (fun b k => (high b k).pull (attach p k))
  · intro s o h
    exact p.contains _ _ h.2 (by rw [persist_roles]; exact h.1.2)
  · intro b k skip
    exact (hard_complete .single).2.push (Short.lower AllClasses.basic_present.objects k skip)
  · exact fun b => (AllClasses.polynomial AllClasses.basic_present.objects z b).2

theorem polynomial_roles (d : Directories) (p : Short.Presentation P)
    (a : Transducer.member .single (Certificate.capacity (interpretation d))) :
    Bounds P d .double .single :=
  small p (upper (Transducer.membership.mpr a) (fun _ _ _ _ _ => Iff.rfl) .single)

theorem polynomial_objects (d : Directories) (p : Short.Presentation P) :
    Bounds (Short.objects P) d .double .single :=
  small p.objects (upper Numeric.directory_member (fun _ _ h q _ =>
    Outer.objects h.2 _ q _ _) .single)

theorem chainless (d : Directories) :
    Bounds (Short.objects Short.chainless) d .double .single :=
  polynomial_objects d Short.presentation

theorem numeric (l : Level) : Bounds unrestricted Numeric.directory l l :=
  combined _ (Transducer.membership.mp Numeric.directory_member) l

/-- The unary capacity test is necessary as well as sufficient. Even
the role-free data instances used for the converse retain their profile. -/
theorem capacity_iff (d : Directories) :
    Transducer.member .single (Certificate.capacity (interpretation d)) ↔
    Transducer.member .single (decision unrestricted d .single false .consistency) := by
  constructor
  · exact fun h => (combined d h .single).1.consistency.1
  · intro h
    have r : (OWL.decision d .single .consistency).Reduces
        (internal unrestricted d .single false .consistency) :=
      ⟨.copy,fun x g => ⟨x,⟨g,trivial,by simp⟩,rfl,Iff.rfl⟩⟩
    exact (Results.capacity_iff d).mpr (Transducer.membership.mp
      ((Transducer.membership.mpr h).pull (r.trans (recover _ (fun _ _ _ => trivial)))))

theorem chainless_iff (d : Directories) :
    Transducer.member .single (Certificate.capacity (interpretation d)) ↔
    Transducer.member .single (decision Short.chainless d .double false .consistency) := by
  constructor
  · exact fun h => (polynomial_roles d Short.presentation h).1.consistency.1
  · intro h
    have keep (s) (o : Document s) (g : Short.chainless s o) : Short.chainless s (persist o) := by
      simpa only [Short.chainless,persist_roles] using g
    exact (Results.chainless_iff d).mpr (Transducer.membership.mp
      ((Transducer.membership.mpr h).pull (recover .consistency keep)))

theorem both_levels_iff (d : Directories) :
    Transducer.member .single (Certificate.capacity (interpretation d)) ↔
      ∀ l, Bounds unrestricted d l l :=
  ⟨combined d,fun h => (capacity_iff d).mpr (h .single).1.consistency.1⟩

end ModalDL.Presence
