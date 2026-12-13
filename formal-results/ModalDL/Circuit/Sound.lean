import ModalDL.Circuit.Driver

/-! The invariant permits an arbitrary number of idle or generating
steps. An accepting state always has an actual certificate, even
along runs longer than the completeness bound. -/
namespace ModalDL.Circuit.Engine
open Time Stack

variable {c : Engine} {v : Prog} {p : Nat → Nat} {x : D}

def Safe (v : Prog) (x : D) (s : Tapes) : State c → Prop
  | .ready => ∃ a, s=store x a
  | .check => ∃ a, s=result v x a
  | .yes => ∃ a, v.run (.pair x a)=.num 1
  | .busy i q => ∃ a n, (c i).Path (some q) s n none (target v x a i)

theorem at_start (g : ∀ i, Realizes v i (c i) p) (i : Mode) (a : D) :
    Safe v x (source x a i) (.busy (c:=c) i (c i).begin) := by
  obtain ⟨n,_,z⟩ := g i x a
  exact ⟨a,n,z⟩

theorem at_end (i : Mode) (a : D) : Safe v x (target v x a i) (leave c i) := by
  cases i with
  | start => exact ⟨.num 0,rfl⟩
  | build f => exact ⟨f.apply a,rfl⟩
  | test => exact ⟨a,rfl⟩

theorem safe_step (g : ∀ i, Realizes v i (c i) p)
    {s : Tapes} {q r : State c} {a : Edits}
    (h : Safe v x s q) (k : Step c q (read s) a r) : Safe v x (edit s a) r := by
  cases k with
  | begin i _ ne =>
    obtain ⟨b,rfl⟩ := h
    cases i with
    | start => contradiction
    | build m => exact at_start g (.build m) b
    | test => exact at_start g .test b
  | @go i q _ a r e =>
    obtain ⟨b,n,u⟩ := h
    cases u with
    | next e' t =>
      rw [e] at e'
      cases e'
      cases r with
      | some j => exact ⟨b,_,t⟩
      | none =>
        have eq {s z n} (r : (c i).Path none s n none z) : s=z := by cases r; rfl
        rw [eq t]
        exact at_end i b
  | halt u =>
    obtain ⟨b,rfl⟩ := h
    change decide (v.run (.pair x b.left)=.num 1) = true at u
    exact ⟨b.left,of_decide_eq_true u⟩

def Valid (c : Engine) (v : Prog) (x : D) (z : (machine c).Config) :=
  Safe (c:=c) v x (triple z.2) z.1

theorem safe_transition (g : ∀ i, Realizes v i (c i) p)
    {u w : (machine c).Config} (h : Valid c v x u) (l : (machine c).transition u w) :
    Valid c v x w := by
  obtain ⟨q,s⟩ := u
  obtain ⟨r,t⟩ := w
  obtain ⟨a,k,e⟩ := l
  change t=(machine c).update s a at e
  change (machine c).valid q ((machine c).read s 0) a r at k
  subst t
  rcases k with k|⟨rfl,rfl⟩
  · change Step c q (triple ((machine c).read s 0)) (triple a) r at k
    have z := heads c (triple s)
    rw [inv_triple] at z
    rw [z] at k
    exact safe_step g h k
  · exact h

theorem sound (g : ∀ i, Realizes v i (c i) p) {k} (l : (machine c).Accepts x.word k) :
    ∃ a, v.run (.pair x a)=.num 1 := by
  have each {u w n} (k : (machine c).Run n u w) (h : Valid c v x u) :
      Valid c v x w := by
    induction k with
    | done => exact h
    | step e _ ih => exact ih (safe_transition g h e)
  obtain ⟨w,m,a⟩ := (Machine.accepts_iff ..).mp l
  have h : Valid c v x ((machine c).begin,(machine c).load x.word) := by
    rw [load]
    exact at_start g .start (.num 0)
  have u := each m h
  change w.1=State.yes (c:=c) at a
  unfold Valid at u
  rw [a] at u
  exact u

end ModalDL.Circuit.Engine
