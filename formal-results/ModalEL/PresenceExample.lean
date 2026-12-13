import ModalEL.Presence

/-! A name at the actual world does not force a common object. The two
worlds in this model have disjoint singleton domains. -/
namespace ModalEL.Presence.Example

def vocab : Vocabulary := ⟨1,0,0⟩
def a : Fin vocab.rigid := ⟨0,by decide⟩
def question : OWLSource vocab := ⟨[],.top,hasObjectValue .top (.inl a)⟩

def disjoint {m} (d : DataMap (vocab.sig m)) : Frame _ d where
  World := Bool
  nonempty := ⟨false⟩
  Object := Bool
  loc w := {
    Obj := Bool, name := fun _ => false, named := fun x => x = false,
    named_ok := fun _ => rfl, atom := fun i x => i = 0 ∧ x = w,
    op := fun _ _ _ => False, dp := fun _ _ _ => False, proxy := fun _ _ => False }
  inhabited _ := ⟨false⟩
  place _ x := x
  inj _ := id
  rigid _ _ _ := rfl
  acc _ _ := True
  refl _ := trivial
  trans := fun _ _ => trivial

theorem actual_only {m} (d : DataMap (vocab.sig m)) :
    Entails question .here d ∧ ¬Entails question .necessary d := by
  constructor
  · intro f w h x hx
    exact (universal_nominal f _ w x).mpr ⟨hx,h.1.2 a⟩
  · intro h
    have model : Models [] (disjoint d) false :=
      ⟨⟨fun u _ => ⟨u,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,by simp⟩
    have here := h (disjoint d) false model true trivial true ⟨rfl,rfl⟩
    have bad := ((universal_nominal (disjoint d) (.inl a) true true).mp here).2
    exact Bool.false_ne_true bad.2

end ModalEL.Presence.Example
