import ModalDL.Regex.Construction

namespace ModalDL.Regex.Grammar
open DL Roles
variable {A : Type} [DecidableEq A] (g : Grammar A)

theorem sound (n) : ∀ a w, (g.build n a).accepts w → Language g.rule a w := by
  induction n with
  | zero => intro a w h; contradiction
  | succ n ih =>
    have derived {xs u} (h : (E.word (g.build n) xs).accepts u) :
        Derives g.rule xs u := Subst.derives ih ((E.word_iff ..).mp h)
    intro a
    rw [build,next]
    apply minimal
    constructor
    · intro w h
      rw [base,E.accepts,E.union_map,E.union_map] at h
      rcases h with ⟨b,e,p⟩|⟨u,e,p⟩
      · rw [E.accepts] at p
        subst w
        exact ((g.mem_letters ..).mp e).2.include (.same _)
      · exact g.use_word e (derived p)
    · intro u v h k
      obtain ⟨b,w,e,s,p⟩ := (g.heads_iff ..).mp h
      exact g.use_word e ((derived p).append (s.1.include k))
    · intro u v k h
      obtain ⟨b,w,e,s,p⟩ := (g.tails_iff ..).mp h
      exact g.use_word e ((s.1.include k : Derives g.rule [b] u).append (derived p))
    · intro h u v k l
      obtain ⟨b,c,e,s,t⟩ := (g.transitive_iff ..).mp h
      exact g.use_word e ((s.1.include k : Derives g.rule [b] u).append (t.1.include l))

variable {p : A → Nat} {inv : A → A}

def During (p : A → Nat) (a : A) (u) := ∀ n, p a < n → (g.build n a).accepts u

theorem lower_word {xs w a n} (h : Subst (g.During p) xs w) (v : Lower p a xs)
    (enough : p a ≤ n) : (E.word (g.build n) xs).accepts w := by
  rw [E.word_iff]
  induction h with
  | nil => exact .nil
  | cons k _ ih =>
    exact .cons (k _ (Nat.lt_of_lt_of_le (v _ (List.mem_cons_self ..)) enough))
      (ih (fun _ e => v _ (List.mem_cons_of_mem _ e)))

theorem same_word (ord : Ordered inv g.rule p) {a b u n}
    (h : g.During p b u) (e : Same g.rule b a) (k : p a ≤ n) :
    (g.next (g.build n) a).accepts u := by
  rw [← g.next_eq e]
  exact h (n+1) (by rw [e.eq_rank ord]; omega)

theorem production (ord : Ordered inv g.rule p) {a xs u} (rule : g.rule a xs)
    (h : Subst (g.During p) xs u) : g.During p a u := by
  intro n e
  cases n with
  | zero => omega
  | succ n =>
    have k : p a ≤ n := Nat.le_of_lt_succ e
    have c := g.closed_next (g.build n) a
    rw [build]
    cases ord.form _ _ rule with
    | strict l =>
      apply c.body
      simp only [base,E.accepts,E.union_map]
      exact Or.inr ⟨_,g.here rule,g.lower_word h l k⟩
    | left eq l =>
      cases h with
      | cons first rest =>
        exact c.post _ _ (g.same_word ord first eq k)
          ((g.tails_iff ..).mpr ⟨_,_,g.here rule,eq.flip,g.lower_word rest l k⟩)
    | right eq l =>
      obtain ⟨x,y,rfl,left,last⟩ := h.split
      exact c.pre _ _ ((g.heads_iff ..).mpr ⟨_,_,g.here rule,eq.flip,g.lower_word left l k⟩)
        (g.same_word ord last.unit_inv eq k)
    | trans x y =>
      cases h with
      | cons first rest =>
        exact c.trans ((g.transitive_iff ..).mpr ⟨_,_,g.here rule,x.flip,y.flip⟩) _ _
          (g.same_word ord first x k) (g.same_word ord rest.unit_inv y k)

theorem complete (ord : Ordered inv g.rule p) {xs w} (h : Derives g.rule xs w) :
    Subst (g.During p) xs w := by
  induction h with
  | nil => exact .nil
  | keep a _ ih =>
    change Subst _ (_::_) ([a] ++ _)
    refine .cons ?_ ih
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [build]
      apply (g.closed_next ..).body
      simp only [base,E.accepts,E.union_map]
      exact Or.inl ⟨a,(g.mem_letters ..).mpr (.refl _),rfl⟩
  | use e _ _ ih jh => exact .cons (g.production ord e ih) jh

theorem exact_at (ord : Ordered inv g.rule p) (a : A) (n) (k : p a < n) :
    (g.build n a).machine.correct g.rule a := by
  intro w
  rw [E.machine_correct]
  exact ⟨g.sound n _ _,fun h => (g.complete ord h).unit_inv n k⟩

end ModalDL.Regex.Grammar
