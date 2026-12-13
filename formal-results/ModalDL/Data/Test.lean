import ModalDL.Certificate.Capacity
import ModalDL.Direct.Expressions

/-! A capacity question as a modal-free document with one name, one
data property, no role laws and no additions to the range directory.
This also works for a zero threshold or an inconsistent pattern. -/
namespace ModalDL.DataTest
open DL OWL Certificate

def sig : Sig := ⟨1,0,0,1⟩
def person : Person sig := .inl ⟨0,by decide⟩
def property : P sig := some ⟨0,by decide⟩

def size (k : Nat) : Fact sig := .member person (.dataCard .exact k property .all)

def clause (k : Nat) : Nat × Bool → Fact sig
  | (i,true) => .member person (.dataCard .minimum k property (Range.read i))
  | (i,false) => .member person (.dataCard .maximum 0 property (Range.read i))

def document (p : Pattern) (k : Nat) : Document sig :=
  ⟨[],size k :: p.map (clause k)⟩

variable {d : Directory} {k : Nat} {p : Pattern}

def selected (f : Frame sig d.map) :=
  (f.loc f.point).row ((f.loc f.point).name person) property

theorem exact_size (f : Frame sig d.map) :
    (size k).holds d f ↔ Count k (selected f) ∧ ¬Count (k+1) (selected f) := by
  simp only [size,Fact.holds,truth,Range.accepts,and_true,Comparison.holds,selected]

theorem signed (f : Frame sig d.map) (exactly : (size k).holds d f) (z : Nat × Bool) :
    (clause k z).holds d f ↔ ∀ v, selected f v → (d.map.mem z.1 v ↔ z.2=true) := by
  have h := (exact_size f).mp exactly
  rcases z with ⟨i,_|_⟩
  · change (¬ Count 1 (fun v => selected f v ∧ d.map.mem i v)) ↔ _
    simp [count_one]
  · change Count k (fun v => selected f v ∧ d.map.mem i v) ↔ _
    constructor
    · intro g v hv
      exact ⟨fun _ => rfl,fun _ => (saturated h.2 g (fun _ a => a.1) v hv).2⟩
    · intro g
      exact count_mono (fun v a => ⟨a,(g v a).mpr rfl⟩) h.1

theorem realize (f : Frame sig d.map) :
    (document p k).models d f ↔
    (Count k (selected f) ∧ ¬Count (k+1) (selected f)) ∧
    ∀ v, selected f v → matchesAll d.map p v := by
  simp only [document,Document.models,List.not_mem_nil,false_implies,implies_true,true_and,
    List.forall_mem_cons,List.forall_mem_map]
  constructor
  · rintro ⟨a,g⟩
    exact ⟨(exact_size f).mp a,fun v hv z hz => (signed f a z).mp (g z hz) v hv⟩
  · rintro ⟨a,g⟩
    have u := (exact_size f).mpr a
    exact ⟨u,fun z hz => (signed f u z).mpr (fun v hv => g v hv z hz)⟩

def row (v : Fin k → d.Val) : Local sig d.map where
  Obj := Unit
  inhabited := ⟨()⟩
  name _ := ()
  atom _ _ := False
  edges _ _ _ := False
  row _ r y := r = property ∧ ∃ i, v i=y
  bottom _ _ h := nomatch h.1

theorem correct (d : Directory) (p : Pattern) (k : Nat) :
    Count k (matchesAll d.map p) ↔ Ask.answer (document p k) d .consistency := by
  constructor
  · rintro ⟨v,h,i⟩
    let f := Direct.Surface.one (row (d:=d) v)
    apply Exists.intro f
    apply (realize f).mpr
    refine ⟨⟨⟨v,fun j => ⟨rfl,j,rfl⟩,i⟩,?_⟩,?_⟩
    · exact fun a => count_range v (count_mono (fun _ u => u.2) a)
    · rintro _ ⟨_,j,rfl⟩
      exact h j
  · rintro ⟨f,g⟩
    obtain ⟨⟨a,_⟩,h⟩ := (realize f).mp g
    exact count_mono h a

theorem allowed (p : Pattern) (k : Nat) :
    admissible (document p k) (Ask.consistency.roots (document p k)) := by
  refine ⟨fun _ => False,⟨?_,?_,id,id,by simp [document]⟩,by simp [document],?_⟩
  · exact ⟨fun _ => 0,fun _ => rfl,fun _ _ h => by simp [Roles.source,document] at h,
      fun _ _ h => by simp [Roles.source,document] at h⟩
  · exact ⟨fun _ => Iff.rfl,fun _ _ _ h => h.elim⟩
  · simp only [Ask.roots,Ask.operands,document,Document.roots,List.flatMap_nil,
      List.nil_append,List.append_nil,OWL.pool,List.forall_mem_flatMap,List.flatMap_cons,
      List.forall_mem_append,List.flatMap_map,Function.comp_apply,List.forall_mem_map]
    constructor
    · simp [size,Fact.roots,Concept.parts,Concept.safeAt]
    · rintro ⟨i,_|_⟩ _ <;> simp [clause,Fact.roots,Concept.parts,Concept.safeAt]

end ModalDL.DataTest
