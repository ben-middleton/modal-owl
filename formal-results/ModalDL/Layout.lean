import ModalDL.Target

namespace ModalDL.Target
open DL Address
variable {s : Sig} {m : Nat} {d : DataMap}

abbrev Digit (s : Sig) (m : Nat) := Column s.names m
def centre : C s m := .atom .centre
def digit (i : Digit s m) : C s m := .atom (.digit i)
def tag (a : Person s) : C s m := .some (.rev (.spoke a)) .top
def flag (i : Fin m) : C s m := .atom (.label i)

def first : C s m :=
  .both centre (.every ((columns s.names m).map fun i => .neg (digit i)))

def digitRules (i : Digit s m) : Theory s m :=
  [.func (.fwd (.step i)),
   .sub (.both centre (digit i)) (.some (.rev (.step i)) (.both centre (.neg (digit i))))] ++
  ((columns s.names m).filter fun j => decide (j ≠ i)).flatMap
    (fun j => carry (.fwd (.step i)) (digit j))

def nameRules (a : Person s) : Theory s m :=
  [.func (.fwd (.spoke a)),.sub (tag a) (.only (.rev (.spoke a)) centre),
    .sub centre (.some (.fwd (.spoke a)) .top)]

def aligned (s : Sig) (m : Nat) : List (Letter s m) :=
  [.home,.zone] ++ (people s).map .spoke ++ (List.finRange s.roles).map .old

def layout (s : Sig) (m : Nat) : Theory s m :=
  [ .sub .top (.some (.fwd .home) centre),
    .incl [.fwd .home,.rev .home] (.fwd .zone), .sub first .anchor ] ++
  ((columns s.names m).flatMap digitRules) ++ ((people s).flatMap nameRules) ++
  (aligned s m).flatMap (fun r =>
    (columns s.names m).flatMap fun i => carry (.fwd r) (digit i))

noncomputable def Model.code (l : Model s m d) (x : l.Obj) : Code s.names m := by
  classical
  exact fun i => decide (l.unary (.digit i) x)

@[simp] theorem code_true (l : Model s m d) (x) (i) :
    l.code x i = true ↔ l.unary (.digit i) x := by simp [Model.code]

@[simp] theorem code_false (l : Model s m d) (x) (i) :
    l.code x i = false ↔ ¬l.unary (.digit i) x := by simp [Model.code]

structure Layout (l : Model s m d) : Prop where
  home : ∀ x, ∃ y, l.edge .home x y ∧ l.unary .centre y
  zone : ∀ x y z, l.edge .home x z → l.edge .home y z → l.edge .zone x y
  anchor : ∀ x, l.unary .centre x → (∀ i, l.code x i = false) → x = l.anchor
  func : ∀ i x y z, l.edge (.step i) x y → l.edge (.step i) x z → y = z
  parent : ∀ i x, l.unary .centre x → l.code x i = true →
    ∃ y, l.edge (.step i) y x ∧ l.unary .centre y ∧ l.code y i = false
  keep : ∀ i j, j ≠ i → ∀ x y, l.edge (.step i) x y → l.code x j = l.code y j
  unique : ∀ a x y z, l.edge (.spoke a) x y → l.edge (.spoke a) x z → y = z
  source : ∀ a x y, l.edge (.spoke a) x y → l.unary .centre x
  total : ∀ a x, l.unary .centre x → ∃ y, l.edge (.spoke a) x y
  align : ∀ r ∈ aligned s m, ∀ x y, l.edge r x y → l.code x = l.code y

theorem layout_iff (l : Model s m d) : l.sat (layout s m) ↔ Layout l := by
  simp only [layout,sat_append,sat_cons,sat_nil,and_true,sat_for,digitRules,nameRules,
    carry_iff,mem_columns,mem_people,forall_const,List.mem_filter,decide_eq_true_eq,
    true_and,Model.holds,first,tag,digit,centre,Model.atC,every_map,Model.rel,walk,
    true_implies,and_true,exists_eq_right]
  constructor
  · rintro ⟨⟨⟨⟨home,zone,anchor⟩,digits⟩,names⟩,align⟩
    refine ⟨home,fun x y z a b => zone x y ⟨z,a,b⟩,?_,fun i => (digits i).1.1,
      ?_,?_,fun a => (names a).1,?_,fun a => (names a).2.2,?_⟩
    · intro x h z
      exact anchor x ⟨h,fun j => (code_false ..).mp (z j)⟩
    · intro i x c b
      obtain ⟨y,e,hy,h⟩ := (digits i).1.2 x ⟨c,(code_true ..).mp b⟩
      exact ⟨y,e,hy,(code_false ..).mpr h⟩
    · intro i j h x y e
      apply Bool.eq_iff_iff.mpr
      simpa using (show l.code x j = true ↔ l.code y j = true by
        rw [code_true,code_true]; exact (digits i).2 j h x y e)
    · intro a x y e
      exact (names a).2.1 y ⟨x,e⟩ x e
    · intro r hr x y e
      funext j
      apply Bool.eq_iff_iff.mpr
      rw [code_true,code_true]
      exact align r hr j x y e
  · intro h
    refine ⟨⟨⟨⟨h.home,?_,?_⟩,fun i => ⟨⟨h.func i,?_⟩,?_⟩⟩,
      fun a => ⟨h.unique a,?_,h.total a⟩⟩,?_⟩
    · rintro x y ⟨z,a,b⟩
      exact h.zone x y z a b
    · rintro x ⟨hx,hb⟩
      exact h.anchor x hx (fun j => (code_false ..).mpr (hb j))
    · rintro x ⟨hx,hb⟩
      obtain ⟨y,e,c,z⟩ := h.parent i x hx ((code_true ..).mpr hb)
      exact ⟨y,e,c,(code_false ..).mp z⟩
    · intro j ne x y e
      rw [← code_true,← code_true,h.keep i j ne x y e]
    · intro x _ y e
      exact h.source a y x e
    · intro r hr j x y e
      rw [← code_true,← code_true,h.align r hr x y e]

namespace Layout
variable {l : Model s m d} (h : Layout l)
include h

theorem centres {x y} (a : l.unary .centre x) (b : l.unary .centre y)
    (e : l.code x = l.code y) : x = y := by
  let f : Scheme l.Obj s.names m := {
    code := l.code
    centre := l.unary .centre
    anchor := l.anchor
    step := fun i => l.edge (.step i)
    zero := h.anchor
    parent := by
      intro x hx i hi
      obtain ⟨z,u,hz,h0⟩ := h.parent i x hx hi
      exact ⟨z,hz,u,(erase_iff ..).mpr ⟨h0,fun j ne => (h.keep i j ne z x u).symm⟩⟩
    single := fun i y _ => h.func i y
  }
  exact f.unique a b e

theorem sameHome {x y} (e : l.edge .home x y) : l.code x = l.code y :=
  h.align _ (by simp [aligned]) x y e

theorem sameSpoke {a x y} (e : l.edge (.spoke a) x y) : l.code x = l.code y :=
  h.align _ (by simp [aligned]) x y e

theorem zone_iff (x y) : l.edge .zone x y ↔ l.code x = l.code y := by
  constructor
  · exact h.align _ (by simp [aligned]) x y
  · intro eq
    obtain ⟨a,xa,ca⟩ := h.home x
    obtain ⟨b,yb,cb⟩ := h.home y
    have same := h.centres ca cb (by rw [← h.sameHome xa,← h.sameHome yb,eq])
    subst b
    exact h.zone x y a xa yb

theorem inside (r : Role s) (x y) (e : l.rel (relabel r) x y) : l.code x = l.code y := by
  cases r with
  | top => exact (h.zone_iff x y).mp e
  | bot => exact False.elim e
  | fwd a => exact h.align (.old a) (by simp [aligned]) x y e
  | rev a => exact (h.align (.old a) (by simp [aligned]) y x e).symm

end Layout
end ModalDL.Target
