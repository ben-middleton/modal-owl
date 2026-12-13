import ModalDL.Automaton.Stage

namespace ModalDL.Regex.Emit
open DL Time Prog Compiler
variable {A : Type} [DecidableEq A] {f : A → D} {g : Grammar A}

def budgetS (n : Nat) := 1+line n n+
  (1+(1+n+square n)+line n (n*(12+n)))

def workspace (n : Nat) := budgetR n + budgetS n + E.space n

theorem workspace_poly : Polynomial workspace := by
  refine (budgetR_poly.add ?_).add E.space_poly
  unfold budgetS line square
  unfold line
  repeat' first | exact Polynomial.var | exact Polynomial.const _ | apply Polynomial.add | apply Polynomial.mul

def ceiling (n : Nat) := n + Grammar.exponent n

theorem ceiling_poly : Polynomial ceiling := .add .var Grammar.exponent_poly

def steps (g : Grammar A) := g.alphabet.length+1

def inc (n : Nat) (_ : A) := n+1

omit [DecidableEq A] in
theorem inc_eq (xs : List A) (n) : xs.foldl inc n = n + xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,inc,List.length_cons]; omega

structure Ample (g : Grammar A) (f : A → D) (n : Nat) : Prop extends Fits g f n where
  stage : ∀ k, k ≤ steps g → ∀ a, (g.build k a).size ≤ n

theorem Fits.ample {n} (h : Fits g f n) : Ample g f (2^(ceiling n)) := by
  have le : n ≤ 2^(ceiling n) :=
    Nat.le_trans (by unfold ceiling; omega : n ≤ ceiling n) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨⟨Nat.le_trans h.input le,Nat.le_trans h.weight le,fun a => Nat.le_trans (h.width a) le⟩,?_⟩
  intro k hk a
  have kr : k ≤ g.weight := by unfold Grammar.weight; unfold steps at hk; omega
  exact Nat.le_trans (g.build_size _ _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.mul_le_mul_left _ kr) (Nat.le_trans
      (Grammar.exponent_poly.mono h.weight) (Nat.le_add_left ..))))

namespace Ample
variable {n} (h : Ample g f n)
include h

theorem code_bound (k) (hk : k ≤ steps g) :
    (entries g f (g.build k)).mass ≤ line n (n*(12+n)) := by
  refine D.seq_bound _ h.letters ?_
  exact fun a _ => Nat.le_trans (E.code_mass f h.width _) (Nat.mul_le_mul_right _ (h.stage k hk a))

theorem scan_bound (ys zs : List A) (e : g.alphabet = ys++zs) :
    (D.pair (.seq f zs) (state g f (g.build (ys.foldl inc 0)))).mass ≤ budgetS n := by
  have eq := congrArg List.length e
  rw [List.length_append] at eq
  rw [D.mass,state,D.mass,directory,D.mass,inc_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (h.remain (by omega)) _)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add
      (Nat.add_le_add_left h.input _) (h.matrixCost _)) _)
      (h.code_bound _ (by unfold steps; omega)))

end Ample

def zeroStage (src pad : Prog) :=
  both (both src (reach src pad)) (map src.left (leaf 0))
def iterateStages (src pad : Prog) := scan src.left (zeroStage src pad) pad (Emit.stage copy.right)
def tableProg (src pad : Prog) := stage (iterateStages src pad)
def allMachines (src pad : Prog) := map (tableProg src pad).right (machine pad.outer current)

def bank (g : Grammar A) : Bank A :=
  ⟨g.machines,fun _ => id,fun _ _ _ => id⟩

namespace Ample
variable {n} (h : Ample g f n) (inj : ∀ a b, f a = f b ↔ a=b)
  {src z : Prog} {x} (input : src.run x = data g f) (pad : workspace n ≤ (z.run x).mass)
include h inj input pad

theorem zero_eval : (zeroStage src z).run x = state g f (g.build 0) := by
  have α : src.left.run x = .seq f g.alphabet := by rw [run_left,input]; rfl
  have m := reach_eval h.toFits inj input (Nat.le_trans (by unfold workspace; omega) pad)
  exact pair_congr (pair_congr input m) (map_eval _ _ _ _ _ _ α (fun _ _ => rfl))

theorem stage_run : (tableProg src z).run x = state g f (g.build (steps g)) := by
  have α : src.left.run x = .seq f g.alphabet := by rw [run_left,input]; rfl
  have step (i : Nat) (a : A) :
      (Emit.stage copy.right).run (.pair (f a) (state g f (g.build i))) =
        state g f (g.build (inc i a)) :=
    At.stage_eval (x:=.pair (f a) (state g f (g.build i))) (v:=copy.right) (g:=g) (f:=f) (z:=g.build i) ⟨inj,rfl⟩
  have loop : (iterateStages src z).run x = state g f (g.build g.alphabet.length) := by
    have l := scan_eval (enc:=fun k => state g f (g.build k)) (a:=0) (op:=inc)
      (step:=Emit.stage copy.right) (pad:=z) α (h.zero_eval inj input pad) step
      (fun ys zs p => Nat.le_trans (h.scan_bound ys zs p) (Nat.le_trans (by unfold workspace; omega) pad))
    rw [inc_eq,Nat.zero_add] at l
    exact l
  exact At.stage_eval (z:=g.build g.alphabet.length) (g:=g) (f:=f) ⟨inj,loop⟩

theorem all_eval :
    (allMachines src z).run x = Enc.bank f g.alphabet (bank g) := by
  have tab : (tableProg src z).right.run x = entries g f (g.build (steps g)) := by
    rw [run_right,h.stage_run inj input pad]; rfl
  refine map_eval _ _ _ _ _ _ tab ?_
  intro a _
  exact machine_eval h.width (e:=g.build (steps g) a) rfl
    (h.stage _ (Nat.le_refl _) a) (Nat.le_trans (by unfold workspace; omega) pad)

end Ample

theorem exponential :
    ∃ p, Polynomial p ∧ ∀ {B : Type} [DecidableEq B] (g : Grammar B) (f : B → D),
      (∀ a b, f a = f b ↔ a=b) → ∀ n, Fits g f n → ∀ z : D, 2^(p n) ≤ z.mass →
      (allMachines copy.left copy.right).run (.pair (data g f) z) =
        Enc.bank f g.alphabet (bank g) := by
  obtain ⟨p,hp,m⟩ := Level.single.absorb workspace_poly ceiling_poly
  refine ⟨p,hp,?_⟩
  intro B _ g f inj n h z hz
  exact h.ample.all_eval inj rfl (Nat.le_trans (m n) hz)

end ModalDL.Regex.Emit
