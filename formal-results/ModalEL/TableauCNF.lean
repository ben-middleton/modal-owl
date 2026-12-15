import ModalEL.ConstantDomain
import ModalDL.Stack.Execution

/-! A CNF for the project’s finite computation tableaux. A cell may select
several tiles. Every pair selected at adjacent cells has to be compatible,
so choosing any one at each cell gives a run. No uniqueness clauses or
additional variables are needed. -/

namespace ModalEL.ConstantDomain.Tableau
open ModalDL ModalDL.Finite ModalDL.Stack
noncomputable section

variable {n m t : Nat} {A : Type} [Finite A]

def pack (cs : List (List (Lit n))) : CNF n cs.length := ⟨cs.toArray, by simp⟩

theorem get_pack (cs : List (List (Lit n))) (j : Fin cs.length) :
    (pack cs).get j = cs.get j := by
  change cs.toArray[j.val]'(by simp) = _
  rw [List.getElem_toArray]
  rfl

def good (σ : Assignment n) (c : List (Lit n)) := ∃ i, (i, σ i) ∈ c

theorem sat_pack (cs : List (List (Lit n))) :
    Sat (pack cs) ↔ ∃ σ, ∀ c ∈ cs, good σ c := by
  simp only [Sat, hit, get_pack]
  apply exists_congr
  intro σ
  constructor
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  · exact fun h j => h _ (cs.get_mem j)

def join (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨i.val + n*j.val, by
    have h := Nat.mul_le_mul_left n j.isLt
    rw [Nat.mul_succ] at h
    omega⟩

private theorem join_inj {i i' : Fin n} {j j' : Fin m}
    (h : join i j = join i' j') : i = i' ∧ j = j' := by
  have e : i.val + n*j.val = i'.val + n*j'.val := congrArg Fin.val h
  have x := congrArg (· % n) e
  have y := congrArg (· / n) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt i'.isLt] at x
  simp only [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
    Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt i'.isLt, Nat.zero_add] at y
  exact ⟨Fin.ext x, Fin.ext y⟩

abbrev count (A : Type) [Finite A] (N : Nat) := (all A).length * (N*N)

def slot (i j : Fin n) (a : A) : Fin (count A n) :=
  join ⟨number a, by classical exact List.idxOf_lt_length (mem a)⟩ (join i j)

private theorem slot_inj {i j k l : Fin n} {a b : A} (h : slot i j a = slot k l b) :
    i = k ∧ j = l ∧ a = b := by
  obtain ⟨tiles, cells⟩ := join_inj h
  exact ⟨(join_inj cells).1, (join_inj cells).2, inject (congrArg Fin.val tiles)⟩

open Classical in
def bad (R : A → Prop) := (all A).filter (fun a => decide (¬R a))

theorem mem_bad (R : A → Prop) (a) : a ∈ bad R ↔ ¬ R a := by
  simp [bad]

def cover (A : Type) [Finite A] (i j : Fin n) :=
  (all A).map fun a => (slot i j a, true)

def edge (R : A → A → Prop) (i j k l : Fin n) :=
  (bad (fun ab : A × A => R ab.1 ab.2)).map fun ab =>
    [(slot i j ab.1, false), (slot k l ab.2, false)]

def border (R : A → Prop) (i j : Fin n) :=
  (bad R).map fun a => [(slot i j a, false)]

/-- A square of side t+1 represents t steps, including both the initial and
the final configuration. The input word affects only the top row. -/
def clauses (P : Palette A) (w : List Bool) (t : Nat) :=
  let full := List.finRange (t+1)
  let short := List.finRange t
  (full.flatMap fun i => full.map (cover A i)) ++
  (short.flatMap fun i => full.flatMap fun j => edge P.walk i.castSucc j i.succ j) ++
  (full.flatMap fun i => short.flatMap fun j => edge P.step i j.castSucc i j.succ) ++
  (full.flatMap fun i => border (P.load w[i.val]?) i 0) ++
  (full.flatMap fun j => border P.west 0 j) ++
  (full.flatMap fun i => border P.endRow i (Fin.last t))

variable (σ : Assignment (count A n))

def chosen (i j : Fin n) (a : A) := σ (slot i j a) = true

private theorem cover_iff (i j : Fin n) :
    good σ (cover A i j) ↔ ∃ a, chosen σ i j a := by
  simp only [good, cover, List.mem_map, mem, true_and, Prod.mk.injEq, chosen]
  exact ⟨fun ⟨_, a, e, h⟩ => ⟨a, e.symm ▸ h.symm⟩, fun ⟨a, h⟩ => ⟨_, a, rfl, h.symm⟩⟩

private theorem pair_iff (x y : Fin (count A n)) :
    good σ [(x,false), (y,false)] ↔ ¬ (σ x = true ∧ σ y = true) := by
  cases hx : σ x <;> cases hy : σ y <;> simp [good, exists_or, hx, hy]

private theorem edge_iff (R : A → A → Prop) (i j k l : Fin n) :
    (∀ c ∈ edge R i j k l, good σ c) ↔
    ∀ a b, chosen σ i j a → chosen σ k l b → R a b := by
  simp only [edge, List.forall_mem_map, mem_bad, pair_iff, chosen]
  constructor
  · intro h a b x y
    exact Classical.byContradiction fun z => h (a,b) z ⟨x,y⟩
  · exact fun h ab hn yes => hn (h _ _ yes.1 yes.2)

private theorem border_iff (R : A → Prop) (i j : Fin n) :
    (∀ c ∈ border R i j, good σ c) ↔ ∀ a, chosen σ i j a → R a := by
  simp only [border, List.forall_mem_map, mem_bad, good, List.mem_singleton,
    Prod.mk.injEq, exists_eq_left, Bool.eq_false_iff, chosen]
  constructor
  · intro h a x
    exact Classical.byContradiction fun z => h a z x
  · exact fun h a hn x => hn (h _ x)

variable (P : Palette A) (w : List Bool) (t : Nat)

theorem clauses_iff (s : Assignment (count A (t+1))) :
    (∀ c ∈ clauses P w t, good s c) ↔
    (∀ i j, ∃ a, chosen s i j a) ∧
    (∀ (i : Fin t) j a b, chosen s i.castSucc j a → chosen s i.succ j b → P.walk a b) ∧
    (∀ i (j : Fin t) a b, chosen s i j.castSucc a → chosen s i j.succ b → P.step a b) ∧
    (∀ i a, chosen s i 0 a → P.load w[i.val]? a) ∧
    (∀ j a, chosen s 0 j a → P.west a) ∧
    (∀ i a, chosen s i (Fin.last t) a → P.endRow a) := by
  simp only [clauses, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    mem_indices, true_implies, cover_iff, edge_iff, border_iff, and_assoc]

theorem sat_iff :
    Sat (pack (clauses P w t)) ↔ ∃ u, P.Fits w (t+1) u := by
  classical
  rw [sat_pack]
  constructor
  · rintro ⟨s, ok⟩
    obtain ⟨filled, across, down, top, west, bottom⟩ := (clauses_iff P w t s).mp ok
    let idx (i : Nat) : Fin (t+1) := if h : i < t+1 then ⟨i,h⟩ else 0
    let u (i j : Nat) := (filled (idx i) (idx j)).choose
    have atCell (i j : Fin (t+1)) : chosen s i j (u i.val j.val) := by
      simp only [u, idx, dif_pos i.isLt, dif_pos j.isLt]
      exact (filled i j).choose_spec
    refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      exact across ⟨i, by omega⟩ ⟨j,hj⟩ _ _ (atCell ..) (atCell ..)
    · intro i j hi hj
      exact down ⟨i,hi⟩ ⟨j, by omega⟩ _ _ (atCell ..) (atCell ..)
    · intro i hi
      exact top ⟨i,hi⟩ _ (atCell ..)
    · intro j hj
      exact west ⟨j,hj⟩ _ (atCell ..)
    · intro i hi
      exact bottom ⟨i,hi⟩ _ (atCell ..)
  · rintro ⟨u, fits⟩
    let s : Assignment (count A (t+1)) := fun x =>
      decide (∃ i j : Fin (t+1), slot i j (u i.val j.val) = x)
    have unique {i j a} (h : chosen s i j a) : u i.val j.val = a := by
      obtain ⟨k, l, e⟩ := of_decide_eq_true h
      obtain ⟨rfl, rfl, rfl⟩ := slot_inj e
      rfl
    refine ⟨s, (clauses_iff P w t s).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun i j => ⟨u _ _, decide_eq_true ⟨i,j,rfl⟩⟩
    · intro i j a b x y
      rw [← unique x, ← unique y]
      exact fits.across i.val j.val (by omega) j.isLt
    · intro i j a b x y
      rw [← unique x, ← unique y]
      exact fits.down i.val j.val i.isLt (by omega)
    · intro i a x
      rw [← unique x]
      exact fits.top i.val i.isLt
    · intro j a x
      rw [← unique x]
      exact fits.left j.val j.isLt
    · intro i a x
      rw [← unique x]
      exact fits.bottom i.val i.isLt

theorem computation (M : Machine) :
    Sat (pack (clauses M.palette w t)) ↔ M.Accepts w t :=
  (sat_iff M.palette w t).trans (M.palette.equivalent.symm.trans (M.tiling w t))

end
end ModalEL.ConstantDomain.Tableau
