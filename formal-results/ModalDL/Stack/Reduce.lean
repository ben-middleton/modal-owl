import ModalDL.Stack.Execution
import ModalDL.Grid.Program

/-! A polynomial transformation for each fixed machine and polynomial
time exponent. A run with fewer steps can wait in its last state.
Every accepted grid, however large, determines a genuine run. -/
namespace ModalDL.Stack
open Time Prog Decision

theorem clock {p} (h : Polynomial p) :
    ∃ f : Prog, ∀ x, (f.run x).list.length=p x.mass := by
  induction h with
  | var =>
    refine ⟨bin .range (op .mass copy) copy,?_⟩
    simp [Op.run,D.indices]
  | const k =>
    exact ⟨lit (.indices k),by simp [D.indices]⟩
  | add _ _ ih jh =>
    obtain ⟨a,g⟩ := ih
    obtain ⟨b,k⟩ := jh
    exact ⟨append a b,by simp [append,Op.run,g,k]⟩
  | mul _ _ ih jh =>
    obtain ⟨a,g⟩ := ih
    obtain ⟨b,k⟩ := jh
    refine ⟨bind a b.outer,?_⟩
    intro x
    change (D.join (D.seq (fun y => b.outer.run (.pair x y))
      (a.run x).list).list).list.length = _
    simp only [D.join,D.list_seq,List.length_map,List.length_flatMap,List.map_map,
      Function.comp_def,run_outer,k,List.map_const',List.map_replicate,List.sum_replicate_nat,g]

theorem prepare {p} (h : Polynomial p) :
    ∃ f : Prog, ∀ x, f.run x=Grid.Build.input (p x.mass) x.word := by
  obtain ⟨f,g⟩ := clock h
  exact ⟨both (Lowering.listing f) (op .serialize copy),
    fun x => Compiler.pair_congr (Lowering.list_range (g x)) rfl⟩

def Within (l : Level) (L : D → Prop) :=
  ∃ (m : Machine) (p : Nat → Nat), Polynomial p ∧
    (∀ x : D, ∀ k, m.Accepts x.word k → L x) ∧
    ∀ x, L x → m.Accepts x.word (l.tower (p x.mass))

theorem enough (l : Level) (n) : l.tower n ≤ Grid.side (Grid.Code.width l n)-1 := by
  cases l <;> simp only [Level.tower,Grid.side,Grid.Code.width,Nat.pow_succ] <;>
    have := Nat.two_pow_pos n <;> have := Nat.two_pow_pos (2^n) <;> omega

theorem reduces {l L} (h : Within l L) : (language L).Reduces (hardInputs l) := by
  obtain ⟨m,p,hp,s,c⟩ := h
  obtain ⟨f,hf⟩ := prepare hp
  refine Reduces.trans (Q:=Grid.problem m.palette.tiles l) ⟨f,?_⟩ (Grid.reduction ..)
  intro x _
  refine ⟨(p x.mass,x.word),trivial,hf x,?_⟩
  let z := Grid.side (Grid.Code.width l (p x.mass))
  have k : 0<z := Grid.side_pos _
  change L x ↔ Nonempty (Grid.Tiling m.palette.tiles x.word z)
  rw [← Nat.sub_add_cancel k,m.tiling]
  exact ⟨fun u => (c x u).mono (enough l _),s x _⟩

end ModalDL.Stack
