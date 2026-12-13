import ModalDL.Transducer.Equivalence
import ModalDL.Data.Objects

/-! Restate the resource classes using stack machines alone. The
decision problems are promise problems on encodings. A machine can
answer arbitrarily outside the promise. The reductions use total
polynomial-time preprocessors and postprocessors. -/
namespace ModalDL.Transducer
open Time Decision FunctionProblem

variable {l : Level}
  {P : Decision.{u}} {Q : Decision.{v}}
  {S : FunctionProblem.{u}} {T : FunctionProblem.{v}}

def member (l : Level) (P : Decision) :=
  ∃ L, Stack.Within l L ∧ ∀ x, P.legal x → (L (P.code x) ↔ P.yes x)

def manyOne (P Q : Decision) :=
  ∃ f, PolyTime f ∧ ∀ x, P.legal x → ∃ y, Q.legal y ∧
    f (P.code x) = Q.code y ∧ (P.yes x ↔ Q.yes y)

def complete (l : Level) (P : Decision) :=
  member l P ∧ ∀ L, Stack.Within l L → manyOne (language L) P

def parallel (l : Level) (S : FunctionProblem) :=
  ∃ L pre post, Stack.Within l L ∧ PolyTime pre ∧ PolyTime post ∧
    ∀ x, S.legal x → post (.pair (S.code x) (replies L (pre (S.code x)))) = S.output x

def metric (S T : FunctionProblem) :=
  ∃ pre post, PolyTime pre ∧ PolyTime post ∧ ∀ x, S.legal x → ∃ y, T.legal y ∧
    pre (S.code x) = T.code y ∧ post (.pair (S.code x) (T.output y)) = S.output x

def fpComplete (l : Level) (S : FunctionProblem) :=
  parallel l S ∧ ∀ f, parallel l (total f) → metric (total f) S

theorem prog (f : Prog) : PolyTime f.run := implement ⟨f,fun _ => rfl⟩
theorem represented {f : D → D} (h : PolyTime f) : ∃ a : Prog, f=a.run := by
  obtain ⟨a,g⟩ := simulate h
  exact ⟨a,(funext g).symm⟩

theorem membership : Member l P ↔ member l P := by
  constructor
  · intro h
    obtain ⟨L,g,t⟩ := h.totalize
    exact ⟨L,(Stack.within_iff ..).mpr g,t⟩
  · rintro ⟨L,g,t⟩
    exact ((Stack.within_iff ..).mp g).pull
      ⟨.copy,fun x h => ⟨P.code x,trivial,rfl,(t x h).symm⟩⟩

theorem many_one : P.Reduces Q ↔ manyOne P Q := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,prog f,h⟩
  · rintro ⟨f,g,h⟩
    obtain ⟨a,rfl⟩ := represented g
    exact ⟨a,h⟩

theorem complete_iff : Complete l P ↔ complete l P := by
  unfold Complete Hard complete
  exact and_congr membership (forall_congr' fun L => imp_congr (Stack.within_iff l L).symm many_one)

theorem parallel_iff : Parallel l S ↔ parallel l S := by
  constructor
  · rintro ⟨L,a,b,g,h⟩
    exact ⟨_,_,_,(Stack.within_iff ..).mpr g,prog a,prog b,h⟩
  · rintro ⟨L,f,g,u,h,k,e⟩
    obtain ⟨a,rfl⟩ := represented h
    obtain ⟨b,rfl⟩ := represented k
    exact ⟨L,a,b,(Stack.within_iff ..).mp u,e⟩

theorem metric_iff : S.Metric T ↔ metric S T := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,prog a,prog b,h⟩
  · rintro ⟨f,g,h,k,e⟩
    obtain ⟨a,rfl⟩ := represented h
    obtain ⟨b,rfl⟩ := represented k
    exact ⟨a,b,e⟩

theorem fp_iff : ParallelComplete l S ↔ fpComplete l S := by
  unfold ParallelComplete ParallelHard fpComplete
  exact and_congr parallel_iff (forall_congr' fun _ => imp_congr parallel_iff metric_iff)

end ModalDL.Transducer
