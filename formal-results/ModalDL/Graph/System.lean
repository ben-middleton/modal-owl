import ModalDL.Graph.Label

/-!
Finite verification of a system of local constraints. The system can
require the existence of objects of specified kinds, enforce one nominal,
and constrain every pair of unary types (for the universal property).
It need not have a finite model.
-/
namespace ModalDL.Graph
open DL Balance
variable {U E : Type}

structure System (U E : Type) where
  m : Nat
  pos : 0 < m
  rev : Reverse E
  allowed : Star U E → Prop
  coexist : U → U → Prop
  anchor : U → Prop
  wishes : (U → Prop) → Prop

namespace System
variable (s : System U E)

structure Model where
  X : Type
  v : X → Star U E
  wire : Wiring v s.rev
  length : ∀ x, (v x).list.length ≤ s.m
  legal : ∀ x, s.allowed (v x)
  pair : ∀ x y, s.coexist (v x).src (v y).src
  unique : ∀ x y, s.anchor (v x).src → s.anchor (v y).src → x=y
  exists_obj : ∀ p, s.wishes p → ∃ x, p (v x).src

abbrev Table := Sheet (Star (Class U s.m) E)

structure Accept (t : s.Table) : Prop where
  checked : Checked t Class.one s.m s.rev
  positive : ∀ z ∈ t, z.2.has 1
  legal : ∀ z ∈ t, s.allowed (z.1.map Class.raw)
  pair : ∀ z ∈ t, ∀ w ∈ t, s.coexist z.1.src.raw w.1.src.raw
  unique : ∀ z ∈ t, ∀ w ∈ t, s.anchor z.1.src.raw → s.anchor w.1.src.raw →
    Class.one z.1.src ∧ z.1.src=w.1.src
  witness : ∀ p, s.wishes p → ∃ z ∈ t, p z.1.src.raw

variable {s}

theorem place {A : Type} {z : A × Size} {t : Sheet A} (a : z ∈ t) (b : z.2.has 1) :
    ∃ x : t.Place, t.entry x=z.1 := by
  induction t with
  | nil => contradiction
  | cons v t ih =>
    rcases v with ⟨v,n⟩
    rcases List.mem_cons.mp a with rfl|k
    · cases n with
      | few n => exact ⟨Sum.inl (⟨0,b⟩ : Fin n),rfl⟩
      | many => exact ⟨Sum.inl (0 : Nat),rfl⟩
    obtain ⟨x,e⟩ := ih k
    exact ⟨Sum.inr x,e⟩

noncomputable def Accept.model {t : s.Table} (h : s.Accept t) : s.Model where
  X := t.Place
  v := fun x => (t.entry x).map Class.raw
  wire := h.checked.wiring.map Class.raw
  length := by
    intro x
    simpa [Star.map] using (h.checked.conditions.valid x).length
  legal := by
    intro x
    obtain ⟨_,e⟩ := t.entry_mem x
    exact h.legal _ e
  pair := by
    intro x y
    obtain ⟨_,e⟩ := t.entry_mem x
    obtain ⟨_,g⟩ := t.entry_mem y
    exact h.pair _ e _ g
  unique := by
    intro x y a b
    obtain ⟨_,e⟩ := t.entry_mem x
    obtain ⟨_,g⟩ := t.entry_mem y
    obtain ⟨u,k⟩ := h.unique _ e _ g a b
    exact h.checked.conditions.single x y u k
  exists_obj := by
    intro p a
    obtain ⟨z,e,b⟩ := h.witness p a
    obtain ⟨x,k⟩ := place e (h.positive _ e)
    exact ⟨x,by rw [k]; exact b⟩

def colCount (n m : Nat) := n*(shades m*(quota m+1))

theorem col_poly {p q} (a : Polynomial p) (b : Polynomial q) :
    Polynomial (fun n => colCount (p n) (q n)) :=
  a.mul (((b.add (b.mul b)).add (.const _)).mul
    ((((Polynomial.const 6).mul b).add (.const _)).add (.const _)))

theorem Model.anchor_single (l : s.Model) {f : l.X → Class U s.m}
    (e : ∀ x, (f x).raw=(l.v x).src) (k : Conditions (l.wire.marked f) Class.one s.m s.rev)
    (x) (g : s.anchor (f x).raw) : Class.one (f x) := by
  apply Classical.byContradiction
  intro b
  have u : size (fun y => f y=f x)=.few 1 := (one_iff (p:=fun y => f y=f x) (x:=x) rfl).mpr (by
    intro y eq
    exact l.unique x y (by rw [← e]; exact g) (by rw [← e,eq]; exact g))
  have h : quota s.m ≤ 1 := (available u _).mp (k.many x b)
  have := s.pos
  unfold quota at h
  omega

theorem Model.certificate (l : s.Model) {us : List U} {es : List E}
    (u : ∀ x, (l.v x).src ∈ us) (z : ∀ x i, (l.v x).link i ∈ es) :
    ∃ t, s.Accept t ∧ t.length ≤ records (colCount us.length s.m) es.length s.m ∧
      Sheet.short t (bits (colCount us.length s.m) es.length s.m) ∧
      ∀ z ∈ t, ∃ x, z.1.map Class.raw=l.v x := by
  obtain ⟨f,e,k⟩ := l.wire.label l.length
  have a (x) : (l.wire.marked f x).src ∈ Class.names us s.m :=
    Class.mem_names (by change (f x).raw ∈ us; rw [e]; exact u x)
  have b (x i) : (l.wire.marked f x).link i ∈ es := by rw [l.wire.link]; apply z
  obtain ⟨t,g,H,len,sz⟩ := k.compress a b
  have limit : (Class.names us s.m).length ≤ colCount us.length s.m := Class.names_length ..
  have P := bounds_poly Polynomial.var (Polynomial.const es.length) (Polynomial.const s.m)
  refine ⟨t,⟨g,fun x w => (sz x w).1,?_,?_,?_,?_⟩,Nat.le_trans len (P.1.mono limit),?_,?_⟩
  · intro x j
    obtain ⟨y,d⟩ := H.source x j
    rw [d,l.wire.erase f Class.raw e]
    exact l.legal y
  · intro x i y j
    obtain ⟨v,d⟩ := H.source x i
    obtain ⟨w,o⟩ := H.source y j
    rw [d,o]; change s.coexist (f v).raw (f w).raw
    rw [e,e]; exact l.pair v w
  · intro x i y j
    obtain ⟨v,d⟩ := H.source x i
    obtain ⟨w,o⟩ := H.source y j
    rw [d,o]; change s.anchor (f v).raw → s.anchor (f w).raw → _
    intro p q
    refine ⟨l.anchor_single e k _ p,?_⟩
    rw [e] at p q
    rw [l.unique v w p q]
  · intro p i
    obtain ⟨x,j⟩ := l.exists_obj p i
    obtain ⟨w,r,o⟩ := H.covers x
    refine ⟨w,r,?_⟩
    rw [o]; change p (f x).raw
    rw [e]; exact j
  · exact fun x i => ⟨(sz x i).1,fun n j => Nat.lt_of_lt_of_le ((sz x i).2 _ j)
      (Nat.pow_le_pow_right (by decide) (P.2.mono limit))⟩
  · intro z i
    obtain ⟨x,a⟩ := H.source z i
    exact ⟨x,by rw [a,l.wire.erase f Class.raw e]⟩

end System
end ModalDL.Graph
