import ModalDL.Regex.Grammar

namespace ModalDL.Regex.Grammar
open DL Roles
variable {A : Type} [DecidableEq A] (g : Grammar A)

/- Start with the empty language and unfold all productions, even
recursive ones. A finite stage is always sound. Closure under prefixes,
suffixes and transitivity makes one stage per rank sufficient. -/

def first (a : A) (w : List A) := w.head?.any (g.equivalent a)
def last (a : A) (w : List A) := w.getLast?.any (g.equivalent a)
def transitive (a : A) :=
  (g.words a).any fun w => w.length == 2 && g.first a w && g.last a w

def base (z : A → E A) (a : A) :=
  E.alt (E.union ((g.letters a).map E.lit)) (E.union ((g.words a).map (E.word z)))

def heads (z : A → E A) (a : A) :=
  E.union (((g.words a).filter (g.last a)).map fun w => E.word z w.dropLast)

def tails (z : A → E A) (a : A) :=
  E.union (((g.words a).filter (g.first a)).map fun w => E.word z w.tail)

def next (z : A → E A) (a) :=
  close (g.heads z a) (g.base z a) (g.tails z a) (g.transitive a)

def build : Nat → A → E A
  | 0, _ => .empty
  | n+1, a => g.next (build n) a

theorem next_eq {a b} (h : Same g.rule a b) (z) : g.next z a = g.next z b := by
  have l : g.last a = g.last b := by funext w; simp only [last,g.same_classes h]
  have f : g.first a = g.first b := by funext w; simp only [first,g.same_classes h]
  simp only [next,heads,base,tails,transitive,words,letters,l,f,g.same_classes h]

theorem first_iff (a w) :
    g.first a w = true ↔ ∃ b u, w = b::u ∧ Same g.rule a b := by
  cases w <;> simp [first,g.equivalent_iff]

theorem last_iff (a w) :
    g.last a w = true ↔ ∃ b u, w = u++[b] ∧ Same g.rule a b := by
  unfold last
  cases e : w.getLast? with
  | none =>
    simp only [Option.any, Bool.false_eq_true,false_iff]
    rintro ⟨b,u,rfl,_⟩
    simp at e
  | some b =>
    obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp e
    simp only [Option.any,g.equivalent_iff]
    constructor
    · exact fun h => ⟨_,_,rfl,h⟩
    · rintro ⟨c,v,h,k⟩
      have j : b = c := by simpa using congrArg List.getLast? h
      exact j.symm ▸ k

theorem transitive_iff (a) : g.transitive a = true ↔
    ∃ x y, [x,y] ∈ g.words a ∧ Same g.rule a x ∧ Same g.rule a y := by
  simp only [transitive,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨w,h,⟨l,x⟩,y⟩
    obtain ⟨b,u,rfl,e⟩ := (g.first_iff ..).mp x
    cases u with
    | nil => simp at l
    | cons c u =>
      simp at l
      subst u
      exact ⟨b,c,h,e,(g.equivalent_iff ..).mp y⟩
  · rintro ⟨x,y,h,p,q⟩
    exact ⟨_,h,⟨rfl,(g.equivalent_iff ..).mpr p⟩,(g.equivalent_iff ..).mpr q⟩

theorem tails_iff (z a u) : (g.tails z a).accepts u ↔
    ∃ b w, b::w ∈ g.words a ∧ Same g.rule a b ∧ (E.word z w).accepts u := by
  rw [tails,E.union_map]
  constructor
  · rintro ⟨w,h,v⟩
    obtain ⟨k,e⟩ := List.mem_filter.mp h
    obtain ⟨b,r,rfl,f⟩ := (g.first_iff ..).mp e
    exact ⟨_,_,k,f,v⟩
  · rintro ⟨b,w,h,p,u⟩
    exact ⟨_,List.mem_filter.mpr ⟨h,(g.first_iff ..).mpr ⟨b,w,rfl,p⟩⟩,u⟩

theorem heads_iff (z a u) : (g.heads z a).accepts u ↔
    ∃ b w, w++[b] ∈ g.words a ∧ Same g.rule a b ∧ (E.word z w).accepts u := by
  rw [heads,E.union_map]
  constructor
  · rintro ⟨w,h,v⟩
    obtain ⟨k,e⟩ := List.mem_filter.mp h
    obtain ⟨b,r,rfl,f⟩ := (g.last_iff ..).mp e
    rw [List.dropLast_concat] at v
    exact ⟨_,_,k,f,v⟩
  · rintro ⟨b,w,h,p,u⟩
    exact ⟨_,List.mem_filter.mpr ⟨h,(g.last_iff ..).mpr ⟨b,w,rfl,p⟩⟩,by rw [List.dropLast_concat]; exact u⟩

theorem closed_next (z a) : Closed (g.heads z a).accepts (g.base z a).accepts
    (g.tails z a).accepts (g.transitive a = true) (g.next z a).accepts := close_closed ..

end ModalDL.Regex.Grammar
