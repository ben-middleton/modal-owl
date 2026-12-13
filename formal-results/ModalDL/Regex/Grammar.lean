import ModalDL.Regex.Closure

/-! A finite presentation of the inclusive role grammar. Unit reachability
is evaluated by allowing one more intermediate letter at a time. -/
namespace ModalDL.Regex
open DL Roles

structure Grammar (A : Type) where
  alphabet : List A
  includes : ∀ a, a ∈ alphabet
  rules : List (A × List A)

namespace Grammar
variable {A : Type} (g : Grammar A)

def rule : Rules A := fun a w => (a,w) ∈ g.rules
def weight := 1+g.alphabet.length+total (fun r => 1+r.2.length) g.rules

theorem positive : 0 < g.weight := by unfold weight; omega

theorem bound {a w} (h : g.rule a w) : w.length ≤ g.weight := by
  have := total_member (fun r : A × List A => 1+r.2.length) (xs:=g.rules) (x:=(a,w)) h
  unfold weight; dsimp at *; omega

theorem num : g.rules.length ≤ g.weight := by
  exact add_left (total_length _ (fun _ => Nat.add_pos_left (by decide) _))

variable [DecidableEq A]

def via : List A → A → A → Bool
  | [], a, b => decide (a=b) || g.rules.contains (b,[a])
  | i::xs, a, b => via xs a b || (via xs a i && via xs i b)

theorem edge {a b} (h : a=b ∨ g.rule b [a]) (xs) : g.via xs a b = true := by
  induction xs with
  | nil => simpa [via,rule] using h
  | cons _ _ ih => simp only [via,ih,Bool.true_or]

theorem via_sound {xs a b} (h : g.via xs a b = true) : Up g.rule a b := by
  induction xs generalizing a b with
  | nil =>
    simp only [via,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    rcases h with rfl|e
    · exact .refl _
    · exact .next (.refl _) e
  | cons i xs ih =>
    rw [via,Bool.or_eq_true,Bool.and_eq_true] at h
    exact h.elim ih (fun h => (ih h.1).trans (ih h.2))

theorem via_concat {xs a b c} (k : b ∈ xs) (h : g.via xs a b = true)
    (e : g.via xs b c = true) : g.via xs a c = true := by
  induction xs generalizing a b c with
  | nil => contradiction
  | cons i xs ih =>
    simp only [via,Bool.or_eq_true,Bool.and_eq_true] at *
    rcases List.mem_cons.mp k with rfl|k
    · exact Or.inr ⟨h.elim id And.left,e.elim id And.right⟩
    · rcases h with h|h <;> rcases e with e|e
      · exact Or.inl (ih k h e)
      · exact Or.inr ⟨ih k h e.1,e.2⟩
      · exact Or.inr ⟨h.1,ih k h.2 e⟩
      · exact Or.inr ⟨h.1,e.2⟩

theorem via_iff (a b) : g.via g.alphabet a b = true ↔ Up g.rule a b := by
  refine ⟨g.via_sound,?_⟩
  intro h
  induction h with
  | refl => exact g.edge (.inl rfl) _
  | next _ e ih => exact g.via_concat (g.includes _) ih (g.edge (.inr e) _)

def equivalent (a b) := g.via g.alphabet a b && g.via g.alphabet b a

theorem equivalent_iff (a b) : g.equivalent a b = true ↔ Same g.rule a b := by
  simp only [equivalent,Same,Bool.and_eq_true,via_iff]

theorem same_classes {a b} (h : Same g.rule a b) : g.equivalent a = g.equivalent b := by
  funext c
  rw [Bool.eq_iff_iff,g.equivalent_iff,g.equivalent_iff]
  exact ⟨fun k => h.flip.trans k,fun k => h.trans k⟩

/-- Every head in the same unit component contributes its own
terminal and all its productions. -/
def letters (a) := g.alphabet.filter (g.equivalent a)
def words (a) := (g.rules.filter (fun r => g.equivalent a r.1)).map Prod.snd

theorem mem_letters (a b) : b ∈ g.letters a ↔ Same g.rule a b := by
  simp [letters,g.includes,equivalent_iff]

theorem mem_words (a w) : w ∈ g.words a ↔ ∃ b, Same g.rule a b ∧ g.rule b w := by
  rw [words,List.mem_map]
  constructor
  · rintro ⟨⟨b,u⟩,h,e⟩
    change u = w at e
    subst u
    obtain ⟨m,q⟩ := List.mem_filter.mp h
    exact ⟨b,(g.equivalent_iff ..).mp q,m⟩
  · rintro ⟨b,h,e⟩
    exact ⟨(b,w),List.mem_filter.mpr ⟨e,(g.equivalent_iff ..).mpr h⟩,rfl⟩

theorem here {a w} (h : g.rule a w) : w ∈ g.words a :=
  (g.mem_words ..).mpr ⟨a,Same.refl _,h⟩

theorem use_word {a w u} (h : w ∈ g.words a) (e : Derives g.rule w u) :
    Language g.rule a u := by
  obtain ⟨b,k,r⟩ := (g.mem_words a w).mp h
  exact k.2.include (Language.rule r e)

end Grammar
end ModalDL.Regex
