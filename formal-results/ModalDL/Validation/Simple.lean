import ModalDL.Validation.Shape

namespace ModalDL.Validation
open DL Roles Regex
variable {s : Sig}

def simple (g : Grammar (Role s)) (t : Table (Role s)) (r : Role s) :=
  !(t.contains (.top,r)) && !(t.contains (.bot,r)) &&
    g.rules.all fun z => !(t.contains (z.1,r)) || decide (z.2.length≤1)

def Usable (g : Grammar (Role s)) (r : Role s) :=
  simple g (paths (dependencies g Role.inv)) r=true

theorem involutive (r : Role s) : r.inv.inv = r := by cases r <;> rfl

variable {g : Grammar (Role s)}

theorem usable_iff (r : Role s) :
    Usable g r ↔ ¬Below g Role.inv .top r ∧ ¬Below g Role.inv .bot r ∧
      ∀ a w, g.rule a w → Below g Role.inv a r → w.length ≤ 1 := by
  simp only [Usable,simple,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,← Bool.not_eq_true,entry]
  constructor
  · exact fun ⟨⟨t,b⟩,h⟩ => ⟨t,b,fun a w p v => (h (a,w) p).resolve_left (fun z => z v)⟩
  · rintro ⟨t,b,h⟩
    exact ⟨⟨t,b⟩,fun z p => Classical.or_iff_not_imp_left.mpr (fun q => h _ _ p (Classical.byContradiction q))⟩

theorem down {a b : Role s} (h : Below g Role.inv a b) (e : Usable g b) : Usable g a := by
  obtain ⟨u,v,t⟩ := (usable_iff _).mp e
  exact (usable_iff _).mpr ⟨fun p => u (p.trans h),fun p => v (p.trans h),
    fun _ _ m p => t _ _ m (p.trans h)⟩

theorem simple_set (g : Grammar (Role s)) : Simple Role.inv g.rule (Usable g) := by
  constructor
  · exact fun a => ⟨down (inverse g Role.inv a),down (inverse_back g _ involutive a)⟩
  · exact fun r w e h => ⟨((usable_iff _).mp h).2.2 r w e (.refl _),
      fun _ a => down (from_body _ _ e a) h⟩

theorem excludes_top : ¬Usable g .top := fun h => ((usable_iff _).mp h).1 (.refl _)
theorem excludes_bot : ¬Usable g .bot := fun h => ((usable_iff _).mp h).2.1 (.refl _)

theorem maximal {S} (h : Simple Role.inv g.rule S) (top : ¬S .top) (bot : ¬S .bot)
    {a} (p : S a) : Usable g a := by
  have good {b c} (u : Below g Role.inv b c) : S c → S b := by
    induction u with
    | refl => exact id
    | next _ e ih =>
      intro x
      apply ih
      rcases (dependency ..).mp e with rfl|⟨w,k,y⟩
      · exact (h.inverse _).mp x
      · exact (h.down _ _ k x).2 _ y
  exact (usable_iff _).mpr ⟨fun e => top (good e p),fun e => bot (good e p),
    fun _ _ k e => (h.down _ _ k (good e p)).1⟩

end ModalDL.Validation
