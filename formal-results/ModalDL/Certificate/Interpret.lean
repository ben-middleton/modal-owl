import ModalDL.Certificate.Row

namespace ModalDL.Certificate.Scene
open DL Roles Target Time Graph Balance
noncomputable section
variable {s : Sig} {m : Nat} {t : Theory s m} {b : Bank (Node s m)}
  {S : Node s m → Prop} {d : DataMap} (l : Scene t b d)

theorem small (g : Admissible t S) : SmallClosed t l.base S := by
  refine ⟨fun a h _ x => (explicit (l.self x) a).mpr ((l.ok x).self _ h),?_⟩
  rintro a r k _ sr x y (rfl|⟨e,h,p⟩)
  · exact (g.top sr).elim
  exact .inr ⟨e,h,(permitted h).unit a r k p⟩

theorem real (h : b.correct (target t)) : Real t (saturate t l.base) := by
  refine ⟨symmetric_closure t l.inv,closure t l.base,fun x y => includes (.inl rfl),?_⟩
  intro x y p
  have n : ¬holds (l.u y) (C.bot (s:=s) (m:=m)) := (l.ok y).concepts _ (bot t)
  exact n ((l.traced.force h (bot t) (l.ok x).reject p).mpr rfl)

theorem exists_anchor : ∃ x, holds (l.u x) (C.anchor (s:=s) (m:=m)) :=
  l.exists_obj _ ⟨_,.inl rfl,rfl⟩

def focus := l.exists_anchor.choose
def fields (p : Field s) (x : l.X) := (l.ok x).data.choose p
def interpretation := build (d:=d) (saturate t l.base) l.focus
  (fun a x => holds (l.u x) (.atom a)) l.fields

theorem data (x) (p : Data s) : dat (d:=d) (l.ok x).data.choose p=l.interpretation.dat p x := by
  cases p <;> rfl

theorem named (x) : holds (l.u x) (C.anchor (s:=s) (m:=m)) ↔ x=l.focus :=
  ⟨fun p => l.unique x l.focus p l.exists_anchor.choose_spec,
    fun e => e.symm ▸ l.exists_anchor.choose_spec⟩

theorem norm (h : b.correct (target t)) (r x y) :
    saturate t l.base (Roles.norm r) x y ↔ l.interpretation.rel r x y :=
  (l.real h).norm_iff (d:=d) l.focus _ _ _ _ _

theorem simple (g : Admissible t S) (h : b.correct (target t)) {r} (e : S (Roles.norm r)) (x y) :
    l.base (Roles.norm r) x y ↔ l.interpretation.rel r x y :=
  (unchanged g.simple (l.small g) e x y).symm.trans (l.norm h ..)

theorem some_iff (h : b.correct (target t)) (x) {r : Target.Op s m} {a}
    (e : C.some r a ∈ terms t) (j : a ∈ terms t) (ih : ∀ y, holds (l.u y) a ↔ l.interpretation.atC a y) :
    holds (l.u x) (.some r a) ↔ l.interpretation.atC (.some r a) x := by
  have k := (l.ok x).concepts _ e
  rw [evaluate] at k
  constructor
  · intro p
    obtain ⟨y,w,v⟩ := l.witness (k.1 p)
    exact ⟨y,(l.norm h ..).mp (includes w),(ih y).mp (v.mpr rfl)⟩
  · rintro ⟨y,w,v⟩
    exact Classical.byContradiction fun p =>
      Bool.false_ne_true ((l.traced.force h j (k.2 p) ((l.norm h ..).mpr w)).mp ((ih y).mpr v))

theorem only_iff (h : b.correct (target t)) (x) {r : Target.Op s m} {a}
    (e : C.only r a ∈ terms t) (j : a ∈ terms t) (ih : ∀ y, holds (l.u y) a ↔ l.interpretation.atC a y) :
    holds (l.u x) (.only r a) ↔ l.interpretation.atC (.only r a) x := by
  have k := (l.ok x).concepts _ e
  rw [evaluate] at k
  constructor
  · exact fun p y w => (ih y).mp ((l.traced.force h j (k.2 p) ((l.norm h ..).mpr w)).mpr rfl)
  intro u
  apply Classical.byContradiction
  intro p
  obtain ⟨y,w,v⟩ := l.witness (k.1 p)
  exact Bool.false_ne_true (v.mp ((ih y).mpr (u y ((l.norm h ..).mp (includes w)))))

theorem truth (g : Admissible t S) (h : b.correct (target t)) (c) (e : c ∈ terms t) (x) :
    holds (l.u x) c ↔ l.interpretation.atC c x := by
  induction c generalizing x with
  | top => exact iff_true_intro ((l.ok x).concepts _ e)
  | bot => exact iff_false_intro ((l.ok x).concepts _ e)
  | atom => rfl
  | anchor => exact l.named x
  | neg a ih =>
    exact Iff.trans ((l.ok x).concepts _ e) (not_congr (ih (inside e (by simp [parts])) _))
  | both a f ih jh =>
    exact Iff.trans ((l.ok x).concepts _ e) (and_congr (ih (inside e (by simp [parts])) _) (jh (inside e (by simp [parts])) _))
  | either a f ih jh =>
    exact Iff.trans ((l.ok x).concepts _ e) (or_congr (ih (inside e (by simp [parts])) _) (jh (inside e (by simp [parts])) _))
  | self r =>
    exact Iff.trans ((l.ok x).concepts _ e) ((explicit (l.self x) _).symm.trans (l.simple g h (r:=r) (safe_term g e) ..))
  | ge n r a ih =>
    have i := inside (b:=a) e (by simp [parts])
    exact (l.ge_iff g x e).trans (count_congr n
      (fun y => and_congr (l.simple g h (r:=r) (safe_term g e).1 _ _) (ih i y)))
  | some r a ih =>
    have i := inside (b:=a) e (by simp [parts])
    exact l.some_iff h x e i (ih i)
  | only r a ih =>
    have i := inside (b:=a) e (by simp [parts])
    exact l.only_iff h x e i (ih i)
  | data n p i =>
    have z := (l.ok x).data.choose_spec.2 _ e
    rw [dataTest,l.data] at z
    exact z

end
end ModalDL.Certificate.Scene
