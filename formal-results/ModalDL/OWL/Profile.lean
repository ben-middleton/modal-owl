import ModalDL.OWL.Correct

/-! Simplicity is checked where the source syntax uses a count,
a self restriction or a restricted property characteristic. The
ground assertions require no new simple roles. -/
namespace ModalDL.OWL
open DL Roles
variable {s : Sig} {S : Role s → Prop} {t : Table s}

def Concept.safeAt (S : Role s → Prop) : Concept s → Prop
  | .self r | .card _ _ r _ => S r
  | _ => True

def Law.simple (S : Role s → Prop) : Law s → Prop
  | .functional r | .inverseFunctional r | .irreflexive r => S r
  | _ => True

structure Document.Allowed (o : Document s) (rs : List (Concept s)) (S : Role s → Prop) :
    Prop extends Base (o.laws.flatMap Law.roles) S where
  roles : ∀ l ∈ o.laws, l.simple S
  terms : ∀ c ∈ pool rs, c.safeAt S

def admissible (o : Document s) (rs : List (Concept s)) := ∃ S, o.Allowed rs S

theorem union_safe {A} (f : A → Expr s) (xs : List A) (h : ∀ a, safe S (f a)) :
    safe S (union (xs.map f)) := by
  induction xs <;> simp [union,Term.allOf,safe,h] at * <;> assumption

theorem ref_safe (S : Role s → Prop) (t : Table s) (a) : safe S (ref t a) := trivial

theorem layer_safe (c) (g : Concept.safeAt S c) : safe S (layer (ref t) c) := by
  cases c with
  | oneOf xs => exact union_safe _ _ (fun _ => trivial)
  | card op k r a =>
    simp only [Concept.safeAt] at g
    cases op <;> simp [layer,restriction,safe,ref_safe] <;> exact g
  | dataCard op k r a => cases op <;> simp [layer,restriction,safe,data]
  | _ => simp [layer,safe,ref_safe,Term.disj,Term.only,Term.bot,Term.box,Term.dia,data] <;> exact g

theorem inclusions_safe (inv : ∀ r, S (Role.inv r) ↔ S r) (l : Law s) (g : l.simple S) :
    ∀ p ∈ l.inclusions t, safe S p.1 ∧ safe S p.2 := by
  cases l <;> simp [Law.simple] at g <;>
    simp only [Law.inclusions,Law.eqv,Law.apart,List.forall_mem_append,List.forall_mem_flatMap,
      List.forall_mem_map,List.forall_mem_cons] <;>
    simp [Law.rigid,Law.func,Term.only,safe,ref_safe,
      data,inv,union_safe _ _ (ref_safe S t), *]

theorem actual_safe (S : Role s → Prop) (t : Table s) (a : Fact s) :
    safe S (a.actual t) := by
  cases a with
  | member => exact ⟨trivial, trivial⟩
  | edge b _ _ _ | datum b _ _ _ => cases b <;> exact ⟨trivial, trivial⟩

theorem Document.profile {o : Document s} {rs : List (Concept s)}
    (g : admissible o rs) : Profile (o.normalize (pool rs)).input := by
  obtain ⟨S,h⟩ := g
  have sub : ∀ p ∈ (o.normalize (pool rs)).input.sub, safe S p.1 ∧ safe S p.2 := by
    simp only [normalize,List.forall_mem_append,definitions,List.forall_mem_flatMap,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨fun c hc => ⟨⟨trivial,layer_safe _ (h.terms c hc)⟩,⟨layer_safe _ (h.terms c hc),trivial⟩⟩,
      fun l hl => inclusions_safe h.simple.inverse l (h.roles l hl)⟩
  refine ⟨S,h.toBase,?_⟩
  simp only [Task.roots,List.forall_mem_append,List.forall_mem_map]
  refine ⟨⟨⟨?_,?_⟩,⟨fun p hp => (sub p hp).1,fun p hp => (sub p hp).2⟩⟩,?_⟩
  · simp only [normalize,List.forall_mem_map,actual_safe,implies_true]
  · simp [normalize]
  · simp only [normalize,List.forall_mem_flatMap]
    intro l _
    cases l <;> simp [Law.keys,Key.map,ref_safe]

end ModalDL.OWL
