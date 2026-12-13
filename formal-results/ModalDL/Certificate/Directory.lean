import ModalDL.Certificate.World

/-! The number of relevant unary tests depends on the occurring terms,
including a counting test for each functionality axiom. -/
namespace ModalDL.Certificate
open DL Roles Target Time
variable {s : Sig} {m : Nat}

def parts : C s m → List (C s m)
  | c@(.neg a) | c@(.some _ a) | c@(.only _ a) | c@(.ge _ _ a) => c :: parts a
  | c@(.both a b) | c@(.either a b) => c :: (parts a ++ parts b)
  | c => [c]

def roots : Ax s m → List (C s m)
  | .sub a b => [a,b]
  | .nonempty a => [a]
  | .func r => [.ge 2 r .top]
  | _ => []

def terms (t : Theory s m) := [.anchor,.top,.bot] ++ ((t.flatMap roots).flatMap parts)

def bill : C s m → Nat
  | .data k _ _ | .ge k _ _ => k
  | .some _ _ | .only _ _ => 1
  | _ => 0

def degree (t : Theory s m) := 1 + total bill (terms t)

theorem positive (t : Theory s m) : 0 < degree t := Nat.add_pos_left (by decide) _

@[simp] theorem own (a : C s m) : a ∈ parts a := by cases a <;> simp [parts]
@[simp] theorem anchor (t : Theory s m) : C.anchor ∈ terms t := by simp [terms]
@[simp] theorem top (t : Theory s m) : C.top ∈ terms t := by simp [terms]
@[simp] theorem bot (t : Theory s m) : C.bot ∈ terms t := by simp [terms]

theorem root {a : Ax s m} {t} (h : a ∈ t) {c} (k : c ∈ roots a) : c ∈ terms t :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,List.mem_flatMap.mpr ⟨_,h,k⟩,own _⟩)

theorem in_parts {a b c : C s m} (h : b ∈ parts a) (k : c ∈ parts b) : c ∈ parts a := by
  induction a with
  | neg _ ih | some _ _ ih | only _ _ ih | ge _ _ _ ih =>
    rw [parts] at h
    rcases List.mem_cons.mp h with rfl|p
    · exact k
    · rw [parts]; exact List.mem_cons_of_mem _ (ih p)
  | both _ _ ih jh | either _ _ ih jh =>
    rw [parts] at h
    rcases List.mem_cons.mp h with rfl|p
    · exact k
    rw [parts]; apply List.mem_cons_of_mem
    exact List.mem_append.mpr ((List.mem_append.mp p).imp ih jh)
  | _ => simp only [parts,List.mem_singleton] at h; subst b; exact k

theorem inside {t : Theory s m} {a b} (h : a ∈ terms t) (k : b ∈ parts a) : b ∈ terms t := by
  rcases List.mem_append.mp h with p|p
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl <;> simp [parts] at k <;> simp [k]
  obtain ⟨c,hc,l⟩ := List.mem_flatMap.mp p
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hc,in_parts l k⟩)

theorem clean_sub {S : Node s m → Prop} {a b} (h : clean S a) (k : b ∈ parts a) : clean S b := by
  induction a with
  | neg _ ih | some _ _ ih | only _ _ ih | ge _ _ _ ih =>
    rw [parts] at k
    rcases List.mem_cons.mp k with rfl|k
    · exact h
    · exact ih (by first | exact h | exact h.2) k
  | both _ _ ih jh | either _ _ ih jh =>
    rw [parts] at k
    rcases List.mem_cons.mp k with rfl|k
    · exact h
    · exact (List.mem_append.mp k).elim (ih h.1) (jh h.2)
  | _ => simp only [parts,List.mem_singleton] at k; subst b; exact h

theorem safe_term {S : Node s m → Prop} {t} (g : Admissible t S) {a} (h : a ∈ terms t) :
    clean S a := by
  rcases List.mem_append.mp h with p|p
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl <;> exact trivial
  obtain ⟨c,hc,l⟩ := List.mem_flatMap.mp p
  obtain ⟨u,hu,hl⟩ := List.mem_flatMap.mp hc
  have k := g.uses u hu
  apply clean_sub _ l
  cases u <;> simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hl
  · rcases hl with rfl|rfl
    · exact k.1
    · exact k.2
  · subst c; exact k
  · subst c; exact ⟨k,trivial⟩

end ModalDL.Certificate
