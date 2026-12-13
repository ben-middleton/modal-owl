import ModalDL.Time.Classification

/-! A total deterministic search on the finite codes. This establishes
effectivity separately from the nondeterministic time bounds. The
exhaustive enumeration is deliberately independent of pruning or
any particular backend. -/
namespace ModalDL.Time
open Decision FunctionProblem

inductive Exponent
  | input
  | value (n : Nat)
  | sum (a b : Exponent)
  | product (a b : Exponent)

def Exponent.eval : Exponent → Nat → Nat
  | .input => id
  | .value n => fun _ => n
  | .sum a b => fun n => a.eval n+b.eval n
  | .product a b => fun n => a.eval n*b.eval n

theorem exponent {p} (h : Polynomial p) : ∃ k : Exponent, p=k.eval := by
  induction h with
  | var => exact ⟨.input,rfl⟩
  | const n => exact ⟨.value n,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := jh
    exact ⟨.sum a b,rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := jh
    exact ⟨.product a b,rfl⟩

def enumerate : Nat → List D
  | 0 => []
  | n+1 =>
    let xs := enumerate n
    ((List.range (2^(n+1))).map D.num ++
      xs.flatMap (fun a => xs.map (D.pair a))).filter (fun v => decide (v.mass ≤ n+1))

theorem enumerated (n : Nat) (v : D) : v∈enumerate n ↔ v.mass ≤ n := by
  induction n generalizing v with
  | zero => simp [enumerate,Nat.ne_of_gt v.pos]
  | succ n ih =>
    rw [enumerate,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    cases v with
    | num k =>
      apply List.mem_append_left
      apply List.mem_map_of_mem
      rw [D.mass] at h
      exact List.mem_range.mpr (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide) (by omega)))
    | pair a b =>
      rw [D.mass] at h
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨a,(ih a).mpr (by omega),
        List.mem_map_of_mem ((ih b).mpr (by omega))⟩

structure Search where
  level : Level
  bound : Exponent
  verify : Prog

def Search.run (a : Search) (x : D) :=
  (enumerate (a.level.tower (a.bound.eval x.mass))).any
    (fun c => decide (a.verify.run (.pair x c)=.num 1))

def Solves (P : Decision) (a : D → Bool) :=
  ∀ x, P.legal x → (a (P.code x) = true ↔ P.yes x)

theorem Decision.Member.search {P : Decision} {l} (g : Member l P) :
    ∃ a : Search, a.level=l ∧ Solves P a.run := by
  obtain ⟨v,p,h,k⟩ := g
  obtain ⟨b,rfl⟩ := exponent h
  refine ⟨⟨l,b,v⟩,rfl,fun x e => ?_⟩
  obtain ⟨s,c⟩ := k x e
  simp only [Search.run,List.any_eq_true,enumerated,decide_eq_true_eq]
  exact ⟨fun ⟨a,_,y⟩ => s a y,c⟩

theorem Decision.CoMember.search {P : Decision} {l} (g : CoMember l P) :
    ∃ a : Search, a.level=l ∧ Solves P (fun x => !(a.run x)) := by
  obtain ⟨a,h,s⟩ := Member.search g
  refine ⟨a,h,fun x g => ?_⟩
  have e : a.run (P.code x)=true ↔ ¬P.yes x := s x g
  simpa using not_congr e

structure BatchSearch where
  pre : Prog
  oracle : Search
  post : Prog

def BatchSearch.run (b : BatchSearch) (x : D) :=
  b.post.run (.pair x (D.seq (fun q => switch (b.oracle.run q)) (b.pre.run x).list))

theorem FunctionProblem.Parallel.search {S : FunctionProblem} {l} (h : Parallel l S) :
    ∃ b : BatchSearch, b.oracle.level=l ∧ ∀ x, S.legal x → b.run (S.code x)=S.output x := by
  obtain ⟨L,a,b,g,k⟩ := h
  obtain ⟨m,e,u⟩ := g.search
  have eq : (fun q => switch (m.run q))=fun q => bit (L q) := by
    funext q
    have v : m.run q=true ↔ L q := u q trivial
    cases w : m.run q with
    | true => rw [bit_yes (v.mp w)]; rfl
    | false => rw [bit_no (fun y => by rw [v.mpr y] at w; contradiction)]; rfl
  refine ⟨⟨a,m,b⟩,e,fun x hx => ?_⟩
  simp only [BatchSearch.run,eq]
  exact k x hx

end ModalDL.Time
