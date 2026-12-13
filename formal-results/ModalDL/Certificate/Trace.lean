import ModalDL.Certificate.Mask

/-! Each marker demands a class value at the end of every accepting
continuation. Pointwise checks suffice for all finite runs, including
epsilon cycles. -/
namespace ModalDL.Certificate
open DL Roles Target Time
variable {s : Sig} {m : Nat}
variable (t : Theory s m) (b : Bank (Node s m))

def start (u : D) (a : Node s m) (c : C s m) (v : Bool) :=
  tracks u a c v (b.name a (b.machine a).start)

def final (u : D) :=
  ∀ a, ∀ c ∈ terms t, ∀ v,
    (∀ q ∈ (b.machine a).final, tracks u a c v (b.name a q) → (holds u c ↔ v=true)) ∧
    (∀ i ∈ (b.machine a).arcs, i.sym=none → tracks u a c v (b.name a i.src) →
      tracks u a c v (b.name a i.dst))

def reads (e : Node s m → Prop) : Option (Node s m) → Prop
  | none => False
  | some r => e r

def transfer (u : D) (e : Node s m → Prop) (z : D) :=
  ∀ a, ∀ c ∈ terms t, ∀ v, ∀ i ∈ (b.machine a).arcs, reads e i.sym →
    tracks u a c v (b.name a i.src) → tracks z a c v (b.name a i.dst)

variable {t b} {X : Type} {d : DataMap} {l : Model s m d}
  {a : Node s m} {c : C s m} {v : Bool}

theorem holds_start (h : b.correct (target t)) (g : Real t (rel l)) (i : c ∈ terms t) (x)
    (k : ∀ y, rel l a x y → (l.atC c y ↔ v=true)) :
    start b (paint l t b x) a c v := by
  apply (tracks_iff _ _ _ v i (List.mem_cons_self ..)).mpr
  exact fun w r y p => k y ((minimal g.rules ..).mp ⟨w,(h a w).mp r,p⟩)

theorem holds_final (t : Theory s m) (b : Bank (Node s m)) (l : Model s m d) (x) :
    final t b (paint l t b x) := by
  intro a c i v
  constructor
  · intro q k h
    have p : b.name a q ∈ stateNames b a :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem k))
    rw [paint_iff _ _ _ i]
    exact (tracks_iff _ _ _ _ i p).mp h [] (.done k) x rfl
  · rintro ⟨p,r,q⟩ k h u
    change r=none at h
    subst r
    obtain ⟨g,z⟩ := arc_names (b:=b) (a:=a) k
    apply (tracks_iff l b x v i z).mpr
    exact fun w e => (tracks_iff _ _ _ _ i g).mp u w (.move k e)

theorem carries (t : Theory s m) (b : Bank (Node s m)) (l : Model s m d)
    (x y) {e : Node s m → Prop} (k : ∀ a, e a → rel l a x y) :
    transfer t b (paint l t b x) e (paint l t b y) := by
  rintro a c i v ⟨p,r,q⟩ j h u
  obtain ⟨g,z⟩ := arc_names (b:=b) (a:=a) j
  cases r with
  | none => contradiction
  | some r =>
    apply (tracks_iff l b y v i z).mpr
    exact fun w f d w' => (tracks_iff _ _ _ _ i g).mp u _ (.move j f) d ⟨y,k r h,w'⟩

structure Traced (t : Theory s m) (b : Bank (Node s m)) (u : X → D) (e : Rel X s m) : Prop where
  terminal : ∀ x, final t b (u x)
  step : ∀ x y, transfer t b (u x) (fun a => e a x y) (u y)

namespace Traced
variable {u : X → D} {e : Rel X s m} (g : Traced t b u e)
include g

theorem run (i : c ∈ terms t) {q w} (r : (b.machine a).Run q w) (x y)
    (k : tracks (u x) a c v (b.name a q)) (p : walk e w x y) : holds (u y) c ↔ v=true := by
  induction r generalizing x with
  | done f =>
    change x=y at p
    subst y
    exact (g.terminal x a c i v).1 _ f k
  | @move q z r w l _ ih =>
    cases z with
    | none => exact ih x ((g.terminal x a c i v).2 _ l rfl k) p
    | some z =>
      obtain ⟨y,r',p⟩ := p
      exact ih y (g.step x y a c i v _ l r' k) p

theorem force (h : b.correct (target t)) (i : c ∈ terms t) {x y}
    (k : start b (u x) a c v) (p : saturate t e a x y) : holds (u y) c ↔ v=true := by
  obtain ⟨w,j,l⟩ := p
  exact g.run i ((h _ _).mpr j) x y k l

end Traced
end ModalDL.Certificate
