import ModalDL.Validation.Simple
import ModalDL.OWL.Questions

/-! A decision procedure for the regularity and simplicity conditions
on decoded documents and their queries. The finite type, directory
and scoping conditions come from the decoded representation. -/
namespace ModalDL.Validation
open DL Roles Regex OWL
variable {s : Sig}

def productions : RoleLaw s → List (Role s × List (Role s))
  | .incl _ .top | .apart .. => []
  | .incl w r => [(r,w),(r.inv,backwards Role.inv w)]

def roleGrammar (rs : List (RoleLaw s)) : Grammar (Role s) :=
  ⟨originals s,mem_originals,rs.flatMap productions⟩

theorem productions_correct (l : RoleLaw s) (a w) :
    (a,w) ∈ productions l ↔ fromLaw l a w := by
  cases l with
  | apart => simp [productions,fromLaw]
  | incl rs r => cases r <;> simp [productions,fromLaw,Orient]

theorem grammar_correct (rs : List (RoleLaw s)) :
    (roleGrammar rs).rule = source rs := by
  funext a w
  apply propext
  simp only [Grammar.rule,roleGrammar,List.mem_flatMap,productions_correct,source]

def pairOK (ok : Role s → Bool) : RoleLaw s → Bool
  | .apart a b => ok a && ok b
  | _ => true

def lawOK (ok : Role s → Bool) : Law s → Bool
  | .functional r | .inverseFunctional r | .irreflexive r => ok r
  | _ => true

def termOK (ok : Role s → Bool) : Concept s → Bool
  | .self r | .card _ _ r _ => ok r
  | _ => true

def test (o : Document s) (xs : List (Concept s)) :=
  let rs := o.laws.flatMap Law.roles
  let g := roleGrammar rs
  let t := paths (dependencies g Role.inv)
  let ok := simple g t
  checkOrder g t && rs.all (pairOK ok) && o.laws.all (lawOK ok) &&
    (OWL.pool xs).all (termOK ok)

def check (o : Document s) (q : Ask s) := test o (q.roots o)

variable {S : Role s → Prop} {ok : Role s → Bool}

theorem pair_sound (a : RoleLaw s) :
    pairOK ok a = true ↔ legal (fun r => ok r=true) a := by
  cases a <;> simp [pairOK,legal]

theorem law_sound (a : Law s) :
    lawOK ok a = true ↔ a.simple (fun r => ok r=true) := by
  cases a <;> simp [lawOK,Law.simple]

theorem term_sound (a : Concept s) :
    termOK ok a = true ↔ a.safeAt (fun r => ok r=true) := by
  cases a <;> simp [termOK,Concept.safeAt]

theorem pair_complete (h : ∀ r, S r → ok r=true) (a : RoleLaw s) (g : legal S a) :
    pairOK ok a = true := by
  cases a with
  | apart a b => exact Bool.and_eq_true_iff.mpr ⟨h _ g.1,h _ g.2⟩
  | _ => rfl

theorem law_complete (h : ∀ r, S r → ok r=true) (a : Law s) (g : a.simple S) :
    lawOK ok a = true := by
  cases a with
  | functional _ | inverseFunctional _ | irreflexive _ => exact h _ g
  | _ => rfl

theorem term_complete (h : ∀ r, S r → ok r=true) (a : Concept s) (g : a.safeAt S) :
    termOK ok a = true := by
  cases a with
  | card _ _ _ _ | self _ => exact h _ g
  | _ => rfl

theorem test_iff (o : Document s) (xs : List (Concept s)) :
    test o xs = true ↔ admissible o xs := by
  let rs := o.laws.flatMap Law.roles
  let g := roleGrammar rs
  have eq : g.rule=source rs := grammar_correct _
  simp only [test,Bool.and_eq_true,List.all_eq_true,order_iff _ _ involutive]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,e⟩
    refine ⟨Usable g,⟨?_,?_,excludes_top,excludes_bot,
      fun i p => (pair_sound i).mp (b i p)⟩,
      fun i p => (law_sound i).mp (c i p),fun i p => (term_sound i).mp (e i p)⟩
    · exact eq ▸ (show Regular Role.inv g.rule from a)
    · have k := simple_set g
      rw [eq] at k
      exact k
  · rintro ⟨S,h⟩
    have k : Simple Role.inv g.rule S := by rw [eq]; exact h.simple
    have u : ∀ r, S r → Usable g r := fun _ p => maximal k h.top h.bot p
    exact ⟨⟨⟨by rw [grammar_correct]; exact h.regular,
      fun i p => pair_complete u i (h.apart i p)⟩,
      fun i p => law_complete u i (h.roles i p)⟩,fun i p => term_complete u i (h.terms i p)⟩

theorem check_iff (o : Document s) (q : Ask s) :
    check o q = true ↔ admissible o (q.roots o) := test_iff ..

instance (o : Document s) (xs : List (Concept s)) : Decidable (admissible o xs) :=
  decidable_of_iff _ (test_iff o xs)

end ModalDL.Validation
