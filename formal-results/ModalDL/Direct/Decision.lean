import ModalDL.Direct.Point

namespace ModalDL.Direct.Surface
open DL OWL
variable {s : Sig}

def decideClass (k : Bool) : ∀ c : Concept s, Decidable (allow k c)
  | .oneOf _ => inferInstanceAs (Decidable (k=true))
  | .neg c => decideClass k c
  | .both c a | .either c a =>
    letI := decideClass k c
    letI := decideClass k a
    inferInstanceAs (Decidable (allow k c ∧ allow k a))
  | .some r c | .only r c | .card _ _ r c =>
    letI := decideClass k c
    inferInstanceAs (Decidable (r ≠ .top ∧ allow k c))
  | .value r _ => inferInstanceAs (Decidable (r ≠ .top ∧ k=true))
  | .self r => inferInstanceAs (Decidable (r ≠ .top))
  | .possible c | .necessary c => decideClass false c
  | .top | .bot | .atom _ | .dataSome .. | .dataOnly .. | .dataValue .. | .dataCard .. =>
    isTrue trivial

instance (k) (c : Concept s) : Decidable (allow k c) := decideClass k c

instance (a : Law s) : Decidable (permitted a) := by
  cases a <;> simp only [permitted] <;> infer_instance

instance (a : Fact s) : Decidable (actual a) := by
  cases a <;> simp only [actual] <;> infer_instance

instance (o : Document s) (q : Ask s) : Decidable (Eligible o q) :=
  decidable_of_iff ((∀ l ∈ o.laws, permitted l) ∧ (∀ a ∈ o.facts, actual a) ∧
    ∀ c ∈ q.operands, allow false c)
    ⟨fun g => ⟨g.1,g.2.1,g.2.2⟩,fun g => ⟨g.laws,g.facts,g.operands⟩⟩

end ModalDL.Direct.Surface
