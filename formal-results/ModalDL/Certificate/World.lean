import ModalDL.Certificate.Closure

namespace ModalDL.Certificate
open DL Roles Target
variable {X : Type} {s : Sig} {m : Nat} {t : Theory s m} {e : Rel X s m}
  {d : DataMap}

def letter : Fresh s m → Letter s m
  | .home => .home
  | .spoke a => .spoke a
  | .step i => .step i
  | .witness i => .witness i

def rel (l : Model s m d) : Rel l.Obj s m
  | .base .bot, _, _ => False
  | .base .top, x, y => l.edge .zone x y
  | .base (.fwd r), x, y => l.edge (.old r) x y
  | .base (.rev r), x, y => l.edge (.old r) y x
  | .aux a false, x, y => l.edge (letter a) x y
  | .aux a true, x, y => l.edge (letter a) y x
  | .universal, _, _ => True

structure Real (t : Theory s m) (e : Rel X s m) : Prop where
  inv : converse e
  rules : closed t e
  top : ∀ x y, e .universal x y
  bot : ∀ x y, ¬e (.base .bot) x y

theorem real_inv {l : Model s m d} (h : l.holds symmetric) : converse (rel l) := by
  intro r x y
  cases r with
  | base r =>
    cases r with
    | top => exact ⟨fun a => h y x ⟨x,a,rfl⟩,fun a => h x y ⟨y,a,rfl⟩⟩
    | _ => rfl
  | aux a b => cases b <;> rfl
  | universal => rfl

theorem rel_norm {l : Model s m d} (g : converse (rel l)) (r x y) :
    rel l (norm r) x y ↔ l.rel r x y := by
  cases r with
  | fwd a => cases a <;> rfl
  | rev a => rw [norm,g]; cases a <;> rfl
  | _ => rfl

theorem path_norm {l : Model s m d} {e : Rel l.Obj s m}
    (h : ∀ r x y, e (norm r) x y ↔ l.rel r x y) (w x y) :
    walk e (w.map norm) x y ↔ walk l.rel w x y := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih => simp only [List.map_cons,walk,h,ih]

theorem real {l : Model s m d} (sym : symmetric ∈ t) (h : l.sat t) : Real t (rel l) := by
  have g := real_inv (h _ sym)
  refine ⟨g,?_,fun _ _ => trivial, fun _ _ => id⟩
  rintro a w ⟨b,k,p⟩ x y z
  cases b <;> try contradiction
  rename_i rs r
  have u (x y) (e : walk (rel l) (rs.map norm) x y) : rel l (norm r) x y :=
    (rel_norm g r _ _).mpr (h _ k x y ((path_norm (rel_norm g) ..).mp e))
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact u _ _ z
  · apply (g _ _ _).mpr
    apply u
    exact (rev_twice (rs.map norm)) ▸ reverse_path g z

def build (e : Rel X s m) (a : X) (u : Atom s m → X → Prop)
    (f : Field s → X → d.Val → Prop) : Model s m d :=
  ⟨X,a,u,fun r => e (forward r),f⟩

theorem Real.norm_iff (g : Real t e) (a u) (f : Field s → X → d.Val → Prop)
    (r x y) : e (norm r) x y ↔ (build (d:=d) e a u f).rel r x y := by
  cases r with
  | fwd => rfl
  | rev q => exact g.inv (forward q) x y
  | top => exact iff_true_intro (g.top x y)
  | bot => exact iff_false_intro (g.bot x y)

theorem Real.incl (g : Real t e) (a u) (f : Field s → X → d.Val → Prop)
    {w r} (k : Ax.incl w r ∈ t) : (build (d:=d) e a u f).holds (.incl w r) :=
  fun x y h => (g.norm_iff (d:=d) a u f r x y).mp
    (g.rules _ _ ⟨_,k,.inl ⟨rfl,rfl⟩⟩ x y
      ((path_norm (l:=build (d:=d) e a u f) (g.norm_iff (d:=d) a u f) ..).mpr h))

end ModalDL.Certificate
