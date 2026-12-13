import ModalDL.Graph.Bound

/-! A maximal partial assignment exists even if the object domain
is uncountable. This elementary chain argument needs no cardinal bound
on that domain. -/
namespace ModalDL.Graph.Maximal
open Classical
noncomputable section
variable {A : Type}
abbrev Set (A : Type) := A → Prop
def below (s t : Set A) := ∀ x, s x → t x
def join (c : Set (Set A)) (x : A) := ∃ s, c s ∧ s x
def chain (c : Set (Set A)) :=
  ∀ s t, c s → c t → below s t ∨ below t s

theorem trans {a b c : Set A} (h : below a b) (k : below b c) : below a c :=
  fun x v => k x (h x v)

theorem eq {a b : Set A} (h : below a b) (k : below b a) : a=b :=
  funext fun x => propext ⟨h x,k x⟩

inductive Built (f : Set A → Set A) : Set A → Prop
  | start : Built f (fun _ => False)
  | next {s} : Built f s → Built f (f s)
  | limit (c) : chain c → (∀ s, c s → Built f s) → Built f (join c)

variable {f : Set A → Set A} (grow : ∀ s, below s (f s))
def closed (f : Set A → Set A) (s : Set A) :=
  ∀ t, Built f t → below t s → ¬below s t → below (f t) s

include grow

theorem compare {s t} (h : closed f s) (e : Built f t) :
    below t s ∨ below (f s) t := by
  induction e with
  | start => exact .inl fun _ g => g.elim
  | @next t b ih =>
    rcases ih with k|k
    · by_cases z : below s t
      · rw [eq k z]; exact .inr fun _ => id
      exact .inl (h t b k z)
    exact .inr (trans k (grow t))
  | limit c _ _ ih =>
    by_cases p : ∀ x, c x → below x s
    · exact .inl fun i ⟨x,b,e⟩ => p x b i e
    obtain ⟨x,u⟩ := not_forall.mp p
    obtain ⟨e,v⟩ := not_imp.mp u
    exact .inr fun i k => ⟨x,e,(ih x e).resolve_left v i k⟩

theorem complete {s} (h : Built f s) : closed f s := by
  induction h with
  | start => exact fun t _ _ k => (k fun _ p => p.elim).elim
  | @next s _ ih =>
    intro t e _ k
    have u := (compare grow ih e).resolve_right k
    by_cases v : below s t
    · rw [eq u v]; exact fun _ => id
    exact trans (ih t e u v) (grow s)
  | limit c _ _ ih =>
    intro t e _ k
    have u : ∃ x, c x ∧ ¬below x t := by
      apply Classical.byContradiction
      exact fun b => k fun i ⟨x,g,l⟩ => Classical.byContradiction fun n =>
        b ⟨x,g,fun w => n (w _ l)⟩
    obtain ⟨x,hx,d⟩ := u
    have a := (compare grow (ih x hx) e).resolve_right (fun v => d (trans (grow x) v))
    exact fun i g => ⟨x,hx,ih x hx t e a d i g⟩

theorem reaches : Built f (join (Built f)) := by
  apply Built.limit _ _ (fun _ h => h)
  exact fun s t p q => ((compare grow (complete grow p) q).imp id (trans (grow s))).symm

theorem fixed : below (f (join (Built f))) (join (Built f)) :=
  fun _ e => ⟨_,(reaches grow).next,e⟩

omit grow in
theorem exists_maximal (P : Set (Set A)) (empty : P (fun _ => False))
    (unions : ∀ c, chain c → (∀ x, c x → P x) → P (join c)) :
    ∃ s, P s ∧ ∀ t, P t → below s t → below t s := by
  let extension (s t) := P t ∧ below s t ∧ ¬below t s
  let step (s) := if h : ∃ t, extension s t then h.choose else s
  have progress (s) : below s (step s) := by
    unfold step; split
    · rename_i h
      exact h.choose_spec.2.1
    exact fun _ => id
  have ok (s) (e : Built step s) : P s := by
    induction e with
    | start => exact empty
    | next _ ih =>
      unfold step; split
      · rename_i h
        exact h.choose_spec.1
      exact ih
    | limit c h _ ih => exact unions c h ih
  let s := join (Built step)
  refine ⟨s,ok _ (reaches progress),?_⟩
  intro t p q
  apply Classical.byContradiction
  intro n
  have g : ∃ t, extension s t := ⟨t,p,q,n⟩
  have h : below (step s) s := fixed progress
  rw [show step s=g.choose from dif_pos g] at h
  exact g.choose_spec.2.2 h

end
end ModalDL.Graph.Maximal
