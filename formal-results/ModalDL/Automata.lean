import ModalDL.Words

/-! A finite transition table with epsilon moves. A state is an index
into the finite list consisting of the start state, final states and
transition endpoints. Tagged unions give fresh indices on extension.
A path with the two home letters uses a private intermediate copy of
the old destination state. -/
namespace ModalDL.Roles
open DL Target
variable {A B Q : Type} {s : Sig} {m : Nat}

structure Arc (Q A : Type) where
  src : Q
  sym : Option A
  dst : Q

structure NFA (A : Type) where
  Q : Type
  start : Q
  final : List Q
  arcs : List (Arc Q A)

namespace NFA

def spell (a : Option A) (w : List A) := match a with
  | none => w
  | some x => x :: w

inductive Run (M : NFA A) : M.Q → List A → Prop
  | done {q} : q ∈ M.final → Run M q []
  | move {q a r w} : (⟨q,a,r⟩ : Arc M.Q A) ∈ M.arcs →
      Run M r w → Run M q (spell a w)

def accepts (M : NFA A) (w) := Run M M.start w
def correct (M : NFA A) (R : Rules A) (a : A) := ∀ w, M.accepts w ↔ Language R a w

def size (M : NFA A) := 1 + M.final.length + 3*M.arcs.length

def singleton (a : A) : NFA A := ⟨Bool,false,[true],[⟨false,some a,true⟩]⟩

theorem singleton_size (a : A) : (singleton a).size = 5 := rfl

theorem singleton_language (a : A) (w : List A) :
    (singleton a).accepts w ↔ w = [a] := by
  constructor
  · intro h
    cases h with
    | done g => simp [singleton] at g
    | @move _ b r v e g =>
      change (⟨false,b,r⟩ : Arc Bool A) ∈ [⟨false,some a,true⟩] at e
      simp only [List.mem_singleton,Arc.mk.injEq] at e
      obtain ⟨_,rfl,rfl⟩ := e
      cases g with
      | done => rfl
      | move f => simp [singleton] at f
  · rintro rfl
    exact Run.move (a:=some a) (r:=true) (by simp [singleton]) (.done (by simp [singleton]))

def old (e : Arc Q (Role s)) : Arc (Q ⊕ Q) (Node s m) :=
  ⟨.inl e.src,e.sym.map .base,.inl e.dst⟩
def enter (p q : Q) : Arc (Q ⊕ Q) (Node s m) :=
  ⟨.inl p,some (.aux .home false),.inr q⟩
def leave (q : Q) : Arc (Q ⊕ Q) (Node s m) :=
  ⟨.inr q,some (.aux .home true),.inl q⟩

def extendArc (e : Arc Q (Role s)) : List (Arc (Q ⊕ Q) (Node s m)) :=
  if e.sym = some .top then [old e,enter e.src e.dst,leave e.dst] else [old e]

def extend (M : NFA (Role s)) : NFA (Node s m) where
  Q := M.Q ⊕ M.Q
  start := .inl M.start
  final := M.final.map .inl
  arcs := M.arcs.flatMap extendArc

variable (M : NFA (Role s))

theorem extend_size : (M.extend (m:=m)).size ≤ 3*M.size := by
  have h : (M.arcs.flatMap (extendArc (m:=m))).length ≤ M.arcs.length * 3 := by
    rw [List.length_flatMap]
    apply total_bound (fun e => (extendArc (m:=m) e).length)
    intro e _
    unfold extendArc; split <;> simp
  simp only [size,extend,List.length_map]; omega

theorem old_mem {e} (h : e ∈ M.arcs) : old e ∈ (M.extend (m:=m)).arcs := by
  refine List.mem_flatMap.mpr ⟨e,h,?_⟩
  unfold extendArc; split <;> simp

theorem via_mem {p q} (h : (⟨p,some .top,q⟩ : Arc M.Q _) ∈ M.arcs) :
    enter p q ∈ (M.extend (m:=m)).arcs ∧ leave q ∈ (M.extend (m:=m)).arcs := by
  constructor <;> exact List.mem_flatMap.mpr ⟨_,h,by simp [extendArc]⟩

theorem arc_cases {e} (mem : e ∈ (M.extend (m:=m)).arcs) :
    (∃ f ∈ M.arcs, e = old f) ∨
    (∃ p q, (⟨p,some .top,q⟩ : Arc M.Q _) ∈ M.arcs ∧ e = enter p q) ∨
    (∃ q, e = leave q) := by
  obtain ⟨⟨p,a,q⟩,h,g⟩ := List.mem_flatMap.mp mem
  unfold extendArc at g
  split at g
  · rename_i k
    change a = some .top at k
    subst a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr (.inl ⟨p,q,h,rfl⟩)
    · exact .inr (.inr ⟨q,rfl⟩)
  · exact .inl ⟨_,h,List.mem_singleton.mp g⟩

theorem expand_run {q w} (h : M.Run q w) {u : List (Node s m)} (e : Subst Block w u) :
    M.extend.Run (.inl q) u := by
  induction h generalizing u with
  | done g =>
    cases e
    exact .done (List.mem_map_of_mem g)
  | @move p a q w g _ ih =>
    cases a with
    | none => exact Run.move (a:=none) (M.old_mem g) (ih e)
    | some a =>
      change Subst Block (a::w) u at e
      cases e with
      | cons l k =>
        cases l with
        | original => exact Run.move (a:=some (.base a)) (M.old_mem g) (ih k)
        | via =>
          have u := M.via_mem (m:=m) g
          exact Run.move (a:=some (.aux .home false)) u.1
            (Run.move (a:=some (.aux .home true)) u.2 (ih k))

def Reading (q : M.Q ⊕ M.Q) (u : List (Node s m)) : Prop :=
  match q with
  | .inl p => ∃ w, M.Run p w ∧ Subst Block w u
  | .inr p => ∃ w v, M.Run p w ∧ Subst Block w v ∧ u = .aux .home true :: v

theorem shrink_run {q u} (h : (M.extend (m:=m)).Run q u) : M.Reading q u := by
  induction h with
  | done g =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp g
    exact ⟨_,.done hp,.nil⟩
  | @move p a q u g _ ih =>
    rcases M.arc_cases g with ⟨⟨i,b,j⟩,h,eq⟩ | ⟨i,j,h,eq⟩ | ⟨j,eq⟩
    · cases eq
      obtain ⟨w,k,t⟩ := ih
      cases b with
      | none => exact ⟨_,.move h k,t⟩
      | some r => exact ⟨_,.move h k,Subst.cons (Block.original r) t⟩
    · cases eq
      obtain ⟨w,v,k,t,rfl⟩ := ih
      exact ⟨_,.move h k,Subst.cons Block.via t⟩
    · cases eq
      obtain ⟨w,k,t⟩ := ih
      exact ⟨w,u,k,t,rfl⟩

theorem extend_correct {R} {a} (e : M.correct R a) :
    (M.extend (m:=m)).correct (Extend R) (.base a) := by
  intro u
  rw [extension]
  constructor
  · intro h
    obtain ⟨w,g,k⟩ := M.shrink_run h
    exact ⟨w,(e w).mp g,k⟩
  · rintro ⟨w,g,k⟩
    exact M.expand_run ((e w).mpr g) k

end NFA
end ModalDL.Roles
