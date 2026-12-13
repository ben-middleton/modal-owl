import ModalDL.Slices
import ModalDL.Counting

/-!
Conditional separation of data rows with ordinary OWL properties.

Each centre stores the rows for its rigid names. A flag g says that two
rows have no common value for g.prop. There is a shadow of each row for
each flag. An active shadow has to retain a common pool of k witnesses
for every true positive test, via a subproperty of that pool. Intersecting
all active shadows therefore preserves the truth of all observed data
restrictions and implements all required separations simultaneously.
-/
namespace ModalDL.Target
open DL

variable {s : Sig} {m : Nat} {d : DataMap}

def dataLaw (F : P s → Data s) : DataLaw s → Ax s m
  | .sub p q => .dsub (F p) (F q)
  | .apart p q => .dapart (F p) (F q)
  | .range p r => .drange (F p) r

def enabled (g : Guard s) : C s m := .atom (.flag g)
def sample (a : Fin s.names) (u : Test s) : Data s := some (.pool a u)
def samplePart (g : Guard s) (a : Fin s.names) (u : Test s) : Data s := some (.part g a u)

def sampleRules (a : Fin s.names) (u : Test s) : Theory s m :=
  [.dsub (sample a u) (stored a u.prop),
   .sub .top (.neg (.data (u.k+1) (sample a u) u.range)),
   .sub (.both centre (ask (stored a) u))
      (.some (.fwd (.spoke (.inl a))) (ask main u)),
   .sub (.both centre (.some (.fwd (.spoke (.inl a))) (ask main u)))
      (ask (stored a) u)]

def shadowRules (g : Guard s) (a : Fin s.names) (u : Test s) : Theory s m :=
  [.dsub (samplePart g a u) (sample a u),
   .dsub (samplePart g a u) (shadow g a u.prop),
   .sub (.both (enabled g) (ask (stored a) u))
      (.data u.k (samplePart g a u) u.range)]

def dataRules (t : Flat s m) : Theory s m :=
  t.task.datas.map (dataLaw main) ++
  (List.finRange s.names).flatMap (fun a =>
    t.task.datas.map (dataLaw (stored a)) ++
    (observed t).flatMap (sampleRules a)) ++
  (guards s).flatMap (fun g =>
    [.dapart (shadow g g.left g.prop) (shadow g g.right g.prop)] ++
    (List.finRange s.names).flatMap (fun a =>
      t.task.datas.map (dataLaw (shadow g a)) ++
      (observed t).flatMap (shadowRules g a)))

structure Pools (l : Model s m d) (a : Fin s.names) (u : Test s) : Prop where
  lower : ∀ x v, l.dat (sample a u) x v → l.dat (stored a u.prop) x v
  upper : ∀ x, ¬Count (u.k+1) (fun v => l.dat (sample a u) x v ∧ d.mem u.range v)
  sync : ∀ x, l.unary .centre x →
    (u.holds d (l.row x (stored a)) ↔
      ∃ y, l.edge (.spoke (.inl a)) x y ∧ u.holds d (l.row y main))

structure Parts (l : Model s m d) (g : Guard s) (a : Fin s.names) (u : Test s) : Prop where
  sub : ∀ x v, l.dat (samplePart g a u) x v → l.dat (sample a u) x v
  copy : ∀ x v, l.dat (samplePart g a u) x v → l.dat (shadow g a u.prop) x v
  size : ∀ x, l.unary (.flag g) x → u.holds d (l.row x (stored a)) →
    Count u.k (fun v => l.dat (samplePart g a u) x v ∧ d.mem u.range v)

def Rows (t : Flat s m) (l : Model s m d) (F : P s → Data s) :=
  ∀ x, ∀ b ∈ t.task.datas, b.holds d (l.row x F)

structure DataOK (t : Flat s m) (l : Model s m d) : Prop where
  main : Rows t l main
  stored : ∀ a, Rows t l (stored a)
  pool : ∀ a, ∀ u ∈ observed t, Pools l a u
  apart : ∀ g x v, l.dat (shadow g g.left g.prop) x v → l.dat (shadow g g.right g.prop) x v → False
  shadow : ∀ g a, Rows t l (shadow g a)
  part : ∀ g a, ∀ u ∈ observed t, Parts l g a u

section
variable (l : Model s m d)

theorem dataLaw_iff (F : P s → Data s) (b : DataLaw s) :
    l.holds (dataLaw F b) ↔ ∀ x, b.holds d (l.row x F) := by cases b <;> rfl

theorem rows_iff (t : Flat s m) (F : P s → Data s) :
    l.sat (t.task.datas.map (dataLaw F)) ↔ Rows t l F := by
  rw [sat_map]; simp only [dataLaw_iff,Rows]
  exact ⟨fun h x b hb => h b hb x,fun h b hb x => h x b hb⟩

theorem pools_iff (a : Fin s.names) (u : Test s) :
    l.sat (sampleRules a u) ↔ Pools l a u := by
  simp only [sampleRules,sat_cons,sat_nil,and_true,Model.holds,Model.atC,true_implies,centre,ask,Model.rel]
  constructor
  · rintro ⟨p,q,r,s'⟩
    exact ⟨p,q,fun x h => ⟨fun z => r x ⟨h,z⟩,fun z => s' x ⟨h,z⟩⟩⟩
  · intro h
    exact ⟨h.lower,h.upper,fun x z => (h.sync x z.1).mp z.2,fun x z => (h.sync x z.1).mpr z.2⟩

theorem parts_iff (g : Guard s) (a : Fin s.names) (u : Test s) :
    l.sat (shadowRules g a u) ↔ Parts l g a u := by
  simp only [shadowRules,sat_cons,sat_nil,and_true,Model.holds,Model.atC,enabled,ask]
  exact ⟨fun ⟨p,q,r⟩ => ⟨p,q,fun x a b => r x ⟨a,b⟩⟩,
    fun h => ⟨h.sub,h.copy,fun x z => h.size x z.1 z.2⟩⟩

theorem data_iff (t : Flat s m) : l.sat (dataRules t) ↔ DataOK t l := by
  simp only [dataRules,sat_append,sat_for,sat_cons,sat_nil,and_true,fin_mem,mem_guards,
    forall_const,rows_iff,parts_iff,pools_iff,Model.holds]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,fun i => (b i).1,fun i => (b i).2,fun g => (c g).1,
      fun g i => ((c g).2 i).1,fun g i => ((c g).2 i).2⟩,
    fun h => ⟨⟨h.main,fun i => ⟨h.stored i,h.pool i⟩⟩,
      fun g => ⟨h.apart g,fun i => ⟨h.shadow g i,h.part g i⟩⟩⟩⟩

end

def intersect {X : Type} (a : Row s d) (b : X → Row s d) (active : X → Prop) : Row s d :=
  fun p v => a p v ∧ ∀ i, active i → b i p v

theorem intersect_law {X : Type} {a : Row s d} {b : X → Row s d} (active : X → Prop)
    (u : DataLaw s) (ha : u.holds d a) (hb : ∀ i, u.holds d (b i)) :
    u.holds d (intersect a b active) := by
  cases u with
  | sub p q => exact fun v h => ⟨ha v h.1,fun i hi => hb i v (h.2 i hi)⟩
  | apart p q => exact fun v h h' => ha v h.1 h'.1
  | range p r => exact fun v h => ha v h.1

def Model.recovered (l : Model s m d) (x : l.Obj) (a : Fin s.names) : Row s d :=
  intersect (l.row x (stored a)) (fun g => l.row x (shadow g a)) (fun g => l.unary (.flag g) x)

namespace DataOK
variable {t : Flat s m} {l : Model s m d} (h : DataOK t l)
include h

theorem laws (x) (a : Fin s.names) (b) (hb : b ∈ t.task.datas) :
    b.holds d (l.recovered x a) :=
  intersect_law _ b (h.stored a x b hb) (fun g => h.shadow g a x b hb)

theorem separate (g : Guard s) (x) (hg : l.unary (.flag g) x) (v) :
    l.recovered x g.left g.prop v → l.recovered x g.right g.prop v → False :=
  fun a b => h.apart g x v (a.2 g hg) (b.2 g hg)

theorem test (x) (a : Fin s.names) (u) (hu : u ∈ observed t) :
    u.holds d (l.recovered x a) ↔ u.holds d (l.row x (Target.stored a)) := by
  unfold Test.holds
  constructor
  · exact count_mono (fun _ z => ⟨z.1.1,z.2⟩)
  · intro pos
    have p := h.pool a u hu
    by_cases someFlag : ∃ g, l.unary (.flag g) x
    · have sat (g) (hg : l.unary (.flag g) x) :=
        (h.part g a u hu).size x hg pos
      have inside (g) (hg : l.unary (.flag g) x) :=
        saturated (p.upper x) (sat g hg)
          (fun v h' => ⟨(h.part g a u hu).sub x v h'.1,h'.2⟩)
      obtain ⟨g,hg⟩ := someFlag
      refine count_mono ?_ (sat g hg)
      intro v hv
      have inPool := (h.part g a u hu).sub x v hv.1
      exact ⟨⟨p.lower x v inPool,fun i hi =>
        (h.part i a u hu).copy x v (inside i hi v ⟨inPool,hv.2⟩).1⟩,hv.2⟩
    · exact count_mono (fun v hv => ⟨⟨hv.1,fun g hg => (someFlag ⟨g,hg⟩).elim⟩,hv.2⟩) pos

end DataOK
end ModalDL.Target
