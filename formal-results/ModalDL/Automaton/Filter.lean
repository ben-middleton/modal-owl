import ModalDL.Automaton.Graph

namespace ModalDL.Regex.Emit
open DL Roles Time Time.Prog Time.Compiler
variable {A B : Type}

def andB (p q : Prog) := tests p 1 q (num 0)
def orB (p q : Prog) := tests p 1 (num 1) q
def eqB (p q : Prog) := test p q (num 1) (num 0)

theorem and_eval {x} {p q : Prog} {a b} (h : p.run x = switch a) (k : q.run x = switch b) :
    (andB p q).run x = switch (a && b) := by cases a <;> rw [andB,run_tests,h,k] <;> rfl
theorem or_eval {x} {p q : Prog} {a b} (h : p.run x = switch a) (k : q.run x = switch b) :
    (orB p q).run x = switch (a || b) := by cases a <;> rw [orB,run_tests,h,k] <;> rfl
theorem eq_eval {x} {p q : Prog} [DecidableEq A] {f : A → D}
    (inj : ∀ a b, f a = f b ↔ a=b) {a b} (h : p.run x = f a) (k : q.run x = f b) :
    (eqB p q).run x = switch (decide (a=b)) := by
  by_cases e : a=b <;> simp [eqB,h,k,inj,e,switch]

def contains (xs a : Prog) :=
  test (bin .index a xs) (op .length xs) (num 0) (num 1)

theorem contains_eval {x} {p q : Prog} [BEq A] [LawfulBEq A] {f : A → D}
    (inj : ∀ a b, f a = f b ↔ a=b) {l : List A} {a}
    (h : p.run x = D.seq f l) (k : q.run x = f a) :
    (contains p q).run x = switch (l.contains a) := by
  simp only [contains,run_test,run_bin,run_op,h,k,Op.run,D.fst,D.snd,D.list_seq,D.num.injEq]
  have eq : f a ∈ l.map f ↔ a ∈ l := by simp [inj]
  by_cases e : a ∈ l
  · rw [if_neg (Nat.ne_of_lt (List.idxOf_lt_length (eq.mpr e))),List.contains_iff_mem.mpr e]
    rfl
  · rw [if_pos (List.idxOf_eq_length (mt eq.mp e)),show l.contains a = false by simp [e]]
    rfl

def select (xs cond : Prog) := bind xs (tests cond 1 (array [current]) (num 0))

theorem select_eval {x} {xs c : Prog} {f : A → D} {l} {p : A → Bool}
    (e : xs.run x = D.seq f l) (h : ∀ a ∈ l, c.run (.pair x (f a)) = switch (p a)) :
    (select xs c).run x = D.seq f (l.filter p) := by
  have k : l.filter p = l.flatMap (fun a => if p a then [a] else []) := by
    clear e h
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons,List.flatMap_cons,ih]
      split <;> simp
  rw [k]
  refine bind_to e ?_
  intro a ha
  rw [run_tests,h a ha]
  cases p a <;> rfl

def anyB (xs a : Prog) := contains (map xs a) (num 1)
theorem any_eval {x} {xs c : Prog} {f : A → D} {l} {p : A → Bool}
    (e : xs.run x = D.seq f l) (h : ∀ a ∈ l, c.run (.pair x (f a)) = switch (p a)) :
    (anyB xs c).run x = switch (l.any p) := by
  have k : l.any p = (l.map p).contains true := by rw [Bool.eq_iff_iff]; simp [List.any_eq_true]
  rw [k]
  exact contains_eval (f:=switch) (fun _ _ => ⟨switch_inj _ _,congrArg switch⟩) (map_to e h) rfl

theorem seq_injective {f : A → D} (inj : ∀ a b, f a = f b ↔ a=b) (l r) :
    D.seq f l = D.seq f r ↔ l=r := by
  induction l generalizing r <;> cases r <;> simp [D.seq,inj, *]

def rule (f : A → D) (v : A × List A) := D.pair (f v.1) (.seq f v.2)

theorem rule_inj {f : A → D} (inj : ∀ a b, f a = f b ↔ a=b) (u v) :
    rule f u = rule f v ↔ u=v := by
  cases u; cases v; simp [rule,inj,seq_injective inj]

theorem pair_inj {f : A → D} (inj : ∀ a b, f a = f b ↔ a=b) (u v) :
    Enc.pairOf f u = Enc.pairOf f v ↔ u=v := by
  cases u; cases v; simp [Enc.pairOf,inj]

end ModalDL.Regex.Emit
