import ModalDL.Automaton.Storage

/-! Oriented grammar extraction from an ordinary theory. Both
directions of the zone property share a letter only when symmetry
is part of the ordinary profile. -/
namespace ModalDL.Regex
open DL Roles Target Time
variable {s : Sig} {m : Nat}

def productions : Ax s m → List (Node s m × List (Node s m))
  | .incl w r => [(norm r,w.map norm),((norm r).inv,backwards Node.inv (w.map norm))]
  | _ => []

def grammar (t : Theory s m) : Grammar (Node s m) :=
  ⟨alphabet s m,mem_alphabet,t.flatMap productions⟩

theorem productions_correct (a : Node s m) (w r) :
    (a,w) ∈ productions r ↔ fromAx r a w := by
  cases r <;> simp [productions,fromAx,Orient]

theorem grammar_correct (t : Theory s m) : (grammar t).rule = target t := by
  funext a w
  apply propext
  simp only [Grammar.rule,grammar,List.mem_flatMap,productions_correct,target]

def prepare (t : Theory s m) := Emit.bank (grammar t)

theorem prepare_correct (t : Theory s m) (h : OrdinaryProfile t) :
    (prepare t).correct (target t) := by
  obtain ⟨_,k⟩ := h
  rw [← grammar_correct]
  exact (grammar t).correct (inv:=Node.inv) (by rw [grammar_correct]; exact k.regular)

namespace Emit
variable {A : Type}

theorem fits (g : Grammar A) (f : A → D) {n} (h : (data g f).mass ≤ n) :
    Fits g f n := by
  refine ⟨h,?_,?_⟩
  · apply Nat.le_trans _ h
    have len := D.seq_length f g.alphabet
    have cost : total (fun v : A × List A => 1+v.2.length) g.rules ≤
        1*total (fun v => (rule f v).mass) g.rules :=
      total_dom _ _ fun v _ => by
        rw [rule,D.mass,Nat.one_mul]
        have := D.seq_length f v.2
        omega
    rw [Nat.one_mul] at cost
    rw [data,D.mass,D.seq_mass (rule f),Grammar.weight]
    omega
  · intro a
    rw [data,D.mass] at h
    have := D.seq_member f (g.includes a)
    omega

theorem column_inj {n} (a b : Address.Column n m) :
    Enc.column a = Enc.column b ↔ a=b := by
  cases a <;> cases b <;> simp [Enc.column,D.tag,Enc.fin_inj]

theorem extra_inj (a b : Fresh s m) : Enc.extra a = Enc.extra b ↔ a=b := by
  cases a <;> cases b <;> simp [Enc.extra,D.tag,column_inj,Enc.fin_inj]

theorem orient_inj (a b : Node s m) : Enc.orient a = Enc.orient b ↔ a=b := by
  have s (u v) : switch u = switch v ↔ u=v := ⟨switch_inj u v,congrArg _⟩
  cases a <;> cases b <;> simp [Enc.orient,D.tag,extra_inj,s]

open Prog Compiler

def normalize (r : Prog) :=
  let q := r.left
  let p := r.right
  let a := p.left
  let i := p.right
  let bit := tests q 0 (num 0) (num 1)
  let fresh := tests a 2 (tag 0) <| tests a 3 (tag 1 i) <|
               tests a 4 (tag 2 i) (tag 3 i)
  tests q 2 (tag 2) <| tests q 3 (tag 0 (tag 3)) <|
  tests a 0 (tag 0 (both q i)) <| tests a 1 (tag 0 (tag 2)) <|
  tag 1 (both fresh bit)

def inverse (r : Prog) :=
  let p := r.right
  let old := tests p.left 0 (tag 1 p.right) (tests p.left 1 (tag 0 p.right) p)
  tests r.left 0 (tag 0 old) <|
  tests r.left 1 (tag 1 (both p.left (tests p.right 0 (num 1) (num 0)))) r

theorem norm_eval {x} {p : Prog} {a : Target.Op s m} (e : p.run x = Enc.op a) :
    (normalize p).run x = Enc.orient (norm a) := by
  cases a with
  | top | bot => simp [normalize,e,Enc.op,D.tag] <;> rfl
  | fwd r | rev r =>
    cases r <;> simp [normalize,e,Enc.op,Enc.letter,D.tag] <;> rfl

theorem inv_eval {x} {p : Prog} {a : Node s m} (e : p.run x = Enc.orient a) :
    (inverse p).run x = Enc.orient a.inv := by
  cases a with
  | universal => simp [inverse,e,Enc.orient,D.tag] <;> rfl
  | base a => cases a <;> simp [inverse,e,Enc.orient,Enc.role,D.tag] <;> rfl
  | aux a b => cases b <;> simp [inverse,e,Enc.orient,switch,D.tag] <;> rfl

def prodRules :=
  let p := copy.right
  let w := map p.left (normalize current)
  let a := normalize p.right
  let b := both (inverse a) (map (reverseList w) (inverse current))
  tests copy.left 2 (array [both a w,b]) (num 0)

theorem productions_eval (r : Ax s m) :
    prodRules.run (Enc.ax r) = D.seq (rule Enc.orient) (productions r) := by
  cases r with
  | incl w a =>
    have l : (map copy.right.left (normalize current)).run (Enc.ax (.incl w a)) =
        .seq Enc.orient (w.map norm) :=
      map_to (a:=Enc.op) rfl (fun _ _ => norm_eval rfl)
    have u : (normalize copy.right.right).run (Enc.ax (.incl w a)) = Enc.orient (norm a) :=
      norm_eval rfl
    refine pair_congr (pair_congr u l) (pair_congr (pair_congr (inv_eval u) ?_) rfl)
    exact map_to (reverse_eval l) (fun _ _ => inv_eval rfl)
  | _ => rfl

end Emit
end ModalDL.Regex
