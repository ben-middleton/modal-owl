import ModalDL.Stack.Machine

/-!
Three pushdown stacks with a common finite alphabet. The first is
the data stack. A finite deterministic controller reads all three
heads and emits one edit per stack. An absent next state exits.
-/
namespace ModalDL.Circuit
open Stack

abbrev Word := List Bool
abbrev Sym := Option Bool
abbrev Tape := List Sym
abbrev Triple (A : Type) := A × A × A
abbrev Tapes := Triple Tape
abbrev Heads := Triple (Option Sym)
abbrev Edits := Triple (Edit Sym)

def read (s : Tapes) : Heads := (s.1.head?,s.2.1.head?,s.2.2.head?)
def edit (s : Tapes) (a : Edits) : Tapes := (a.1.run s.1,a.2.1.run s.2.1,a.2.2.run s.2.2)
def skip : Edits := (.keep,.keep,.keep)

structure Controller where
  Q : Type
  finite : Finite Q
  begin : Q
  step : Q → Heads → Edits × Option Q

attribute [instance] Controller.finite

namespace Controller
variable {c d : Controller} {s t u : Tapes} {m n : Nat}

inductive Path (c : Controller) : Option c.Q → Tapes → Nat → Option c.Q → Tapes → Prop
  | refl (q s) : Path c q s 0 q s
  | next {q s a r t n z} : c.step q (read s)=(a,r) → Path c r (edit s a) n z t →
      Path c (some q) s (n+1) z t

def Run (c : Controller) (s : Tapes) (n : Nat) (t : Tapes) :=
  c.Path (some c.begin) s n none t

theorem Path.chain {p q r} (g : c.Path p s n q t) (h : c.Path q t m r u) :
    c.Path p s (n+m) r u := by
  induction g with
  | refl => simpa using h
  | next a _ ih => rw [Nat.succ_add]; exact .next a (ih h)

theorem Path.map {p r} (g : c.Path p s n r t)
    (f : c.Q → d.Q) (z : Option d.Q)
    (k : ∀ q v a j, c.step q v=(a,j) → d.step (f q) v=(a,j.elim z (some ∘ f))) :
    d.Path (p.elim z (some ∘ f)) s n (r.elim z (some ∘ f)) t := by
  induction g with
  | refl => exact .refl ..
  | next a _ ih => exact .next (k _ _ _ _ a) ih

theorem Path.growth {p q} (g : c.Path p s n q t) : t.1.length ≤ s.1.length+n := by
  induction g with
  | refl => exact Nat.le_refl _
  | @next _ s a _ _ _ _ _ _ ih =>
    have h : (edit s a).1.length ≤ s.1.length+1 := by
      simp only [edit]
      cases a.1 <;> simp [Edit.run] <;> omega
    omega

theorem Run.growth (g : c.Run s n t) : t.1.length ≤ s.1.length+n := Path.growth g

def atomic (a : Heads → Edits) : Controller :=
  ⟨Unit,inferInstance,(),fun _ h => (a h,none)⟩

theorem act (a : Heads → Edits) (s) : (atomic a).Run s 1 (edit s (a (read s))) :=
  Path.next rfl (.refl ..)

def seq (c d : Controller) : Controller where
  Q := c.Q ⊕ d.Q
  finite := inferInstance
  begin := .inl c.begin
  step
    | .inl q,h =>
      let a := c.step q h
      (a.1,a.2.elim (some (.inr d.begin)) (some ∘ Sum.inl))
    | .inr q,h =>
      let a := d.step q h
      (a.1,a.2.elim none (some ∘ Sum.inr))

theorem Run.thenDo (g : c.Run s n t) (h : d.Run t m u) : (seq c d).Run s (n+m) u := by
  have a : (seq c d).Path (some (.inl c.begin)) s n (some (.inr d.begin)) t :=
    Path.map g (d:=seq c d) Sum.inl (some (.inr d.begin)) (by
      intro q v a j k; simp only [seq,k])
  have b : (seq c d).Path (some (.inr d.begin)) t m none u :=
    Path.map h (d:=seq c d) Sum.inr none (by intro q v a j k; simp only [seq,k])
  exact a.chain b

def branch (p : Heads → Bool) (c d : Controller) : Controller where
  Q := Option (c.Q ⊕ d.Q)
  finite := inferInstance
  begin := none
  step
    | none,h => (skip,some (some (if p h then .inl c.begin else .inr d.begin)))
    | some (.inl q),h =>
      let a := c.step q h
      (a.1,a.2.elim none (some ∘ some ∘ Sum.inl))
    | some (.inr q),h =>
      let a := d.step q h
      (a.1,a.2.elim none (some ∘ some ∘ Sum.inr))

theorem left (p : Heads → Bool) (a : p (read s)=true) (g : c.Run s n t) :
    (branch p c d).Run s (n+1) t := by
  have e : (branch p c d).Path (some (some (.inl c.begin))) s n none t :=
    Path.map g (d:=branch p c d) (some ∘ Sum.inl) none
      (by intro q v a j k; simp only [branch,Function.comp_apply,k])
  exact Path.next (a:=skip) (r:=some (some (.inl c.begin))) (by simp [branch,a]) e

theorem right (p : Heads → Bool) (a : p (read s)=false) (g : d.Run s n t) :
    (branch p c d).Run s (n+1) t := by
  have e : (branch p c d).Path (some (some (.inr d.begin))) s n none t :=
    Path.map g (d:=branch p c d) (some ∘ Sum.inr) none
      (by intro q v a j k; simp only [branch,Function.comp_apply,k])
  exact Path.next (a:=skip) (r:=some (some (.inr d.begin))) (by simp [branch,a]) e

def loop (p : Heads → Bool) (c : Controller) : Controller where
  Q := Option c.Q
  finite := inferInstance
  begin := none
  step
    | none,h => (skip,if p h then some (some c.begin) else none)
    | some q,h =>
      let a := c.step q h
      (a.1,a.2.elim (some none) (some ∘ some))

theorem stop (p : Heads → Bool) (a : p (read s)=false) :
    (loop p c).Run s 1 s :=
  Path.next (a:=skip) (r:=none) (by simp [loop,a]) (.refl ..)

theorem again {p : Heads → Bool} (a : p (read s)=true) (g : c.Run s n t)
    (h : (loop p c).Run t m u) : (loop p c).Run s (n+m+1) u := by
  have e : (loop p c).Path (some (some c.begin)) s n (some none) t :=
    Path.map g (d:=loop p c) some (some none) (by intro q v a j k; simp only [loop,k])
  exact Path.next (a:=skip) (r:=some (some c.begin)) (by simp [loop,a]) (e.chain h)

end Controller
end ModalDL.Circuit
