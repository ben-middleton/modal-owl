import ModalDL.OWL.Syntax

/-! Only the immediate children of a constructor occur in its definition.
In particular exact cardinality duplicates a reference of constant depth. -/
namespace ModalDL.OWL
open DL
variable {s : Sig} {d : Directory}

def union (cs : List (Expr s)) : Expr s := .neg (.allOf (cs.map Term.neg))

def restriction (op : Comparison) (k : Nat) (test : Nat → Expr s) : Expr s :=
  match op with
  | .minimum => test k
  | .maximum => .neg (test (k+1))
  | .exact => .conj (test k) (.neg (test (k+1)))

def data (p : P s) (r : Range) (k : Nat := 1) : Expr s := .data ⟨p,r.index,k⟩

def original (i : Nat) := 2*i

def layer (a : Concept s → Expr s) : Concept s → Expr s
  | .top => .top
  | .bot => .bot
  | .atom i => .atom (original i)
  | .oneOf as => union (as.map Term.nom)
  | .neg c => .neg (a c)
  | .both c e => .conj (a c) (a e)
  | .either c e => .disj (a c) (a e)
  | .some r c => .ex r (a c)
  | .only r c => .only r (a c)
  | .value r i => .ex r (.nom i)
  | .self r => .self r
  | .card op k r c => restriction op k (fun j => .ge j r (a c))
  | .dataSome p i => data p (.pos i)
  | .dataOnly p i => .neg (data p (.outside i))
  | .dataValue p i => data p (.point i)
  | .dataCard op k p r => restriction op k (fun j => data p r j)
  | .possible c => .dia (a c)
  | .necessary c => .box (a c)

section Evaluation

variable {dm : DataMap} (f : Frame s dm) (w : f.World) (x : (f.loc w).Obj)

theorem count_one {X : Type} (p : X → Prop) : Count 1 p ↔ ∃ x, p x := by
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨_,h 0⟩
  · rintro ⟨y,h⟩
    exact ⟨fun _ => y,fun _ => h,fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem eval_disj (c e) :
    eval f (.disj c e) w x ↔ eval f c w x ∨ eval f e w x := by
  simp [Term.disj,eval,← not_or]

@[simp] theorem eval_only (r c) : eval f (.only r c) w x ↔
    ∀ y, (f.loc w).rel r x y → eval f c w y := by simp [Term.only,eval]

@[simp] theorem eval_union (cs) : eval f (union cs) w x ↔ ∃ c ∈ cs, eval f c w x := by
  have h (xs : List (Expr s)) :
      eval f (.allOf (xs.map Term.neg)) w x ↔ ∀ c ∈ xs, ¬ eval f c w x := by
    induction xs <;> simp [Term.allOf,eval, *]
  simp [union,eval,h]

theorem eval_restriction {X : Type} (op k t) (p : X → Prop)
    (g : ∀ j, eval f (t j) w x ↔ Count j p) :
    eval f (restriction op k t) w x ↔ op.holds k p := by
  cases op <;> simp only [restriction,Comparison.holds,eval,g]

end Evaluation

theorem eval_data (f : Frame s d.map) (w x p r k) :
    eval f (data p r k) w x ↔ Count k (fun v => (f.loc w).row x p v ∧ r.accepts d v) := by
  simp only [data,eval,Test.holds,d.atIndex]

theorem eval_value (f : Frame s d.map) (w x p i) :
    eval f (data p (.point i)) w x ↔ (f.loc w).row x p (d.literal i) := by
  simp only [eval_data,count_one,Range.accepts,exists_eq_right]

abbrev Valuation {dm} (f : Frame s dm) := Nat → ∀ w, (f.loc w).Obj → Prop

def assign {dm} (f : Frame s dm) (b : Valuation f) : Frame s dm :=
  { f with loc := fun w => {f.loc w with atom := fun i => b i w} }

def atoms {dm} (f : Frame s dm) : Valuation f := fun i w => (f.loc w).atom i

theorem assign_atoms {dm} (f : Frame s dm) : assign f (atoms f) = f := rfl

def Matches {f : Frame s d.map} (u v : Valuation f) (a : Concept s → Expr s) (c : Concept s) :=
  ∀ w x, eval (assign f v) (a c) w x ↔ truth d (assign f u) c w x

theorem eval_layer {f : Frame s d.map} {u v : Valuation f}
    (old : ∀ i w x, v (original i) w x ↔ u i w x) (a : Concept s → Expr s) (c)
    (h : ∀ e ∈ Concept.children c, Matches (d:=d) (f:=f) u v a e) :
    Matches (d:=d) (f:=f) u v (layer a) c := by
  intro w x
  cases c with
  | top | self => rfl
  | atom i => exact old i w x
  | bot => simp [layer,Term.bot,eval,truth]
  | oneOf l => rw [layer,eval_union,Query.any_map]; rfl
  | neg c => exact not_congr (h c (by simp [Concept.children]) w x)
  | both c e =>
    exact and_congr (h c (by simp [Concept.children]) w x)
      (h e (by simp [Concept.children]) w x)
  | either c e =>
    rw [layer,eval_disj]
    exact or_congr (h c (by simp [Concept.children]) w x) (h e (by simp [Concept.children]) w x)
  | some r c =>
    exact exists_congr fun y => and_congr Iff.rfl (h c (by simp [Concept.children]) w y)
  | only r c =>
    rw [layer,eval_only]
    exact forall_congr' fun y => imp_congr_right fun _ => h c (by simp [Concept.children]) w y
  | value r i => simp [layer,eval,truth,assign,Local.rel]
  | card op k r c =>
    rw [layer,truth]
    refine eval_restriction (assign f v) w x op k (fun i => .ge i r (a c)) _ ?_
    intro j
    rw [eval]
    exact count_congr j (fun y => and_congr Iff.rfl (h c (by simp [Concept.children]) w y))
  | dataSome p i => exact (eval_data ..).trans (count_one _)
  | dataOnly p i =>
    rw [layer,eval,eval_data,count_one]
    simp [truth,Range.accepts,assign]
  | dataValue p i => exact eval_value ..
  | dataCard op k p r => exact eval_restriction _ _ _ op k _ _ (fun _ => eval_data ..)
  | possible c =>
    exact exists_congr fun z => exists_congr fun y =>
      and_congr Iff.rfl (h c (by simp [Concept.children]) z y)
  | necessary c =>
    exact forall_congr' fun z => forall_congr' fun y => imp_congr_right fun _ =>
      h c (by simp [Concept.children]) z y

end ModalDL.OWL
