import ModalDL.Rename

namespace ModalDL.Direct
open DL Roles
variable {s : Sig} {t : Input s}

def liftIndex (i : R s) : R (more s) := i.castSucc

theorem old_map : @old s = rename (s:=s) (v:=more s) liftIndex :=
  funext fun a => by cases a <;> rfl

theorem old_law_map : @oldLaw s = renameLaw (s:=s) (v:=more s) liftIndex := by
  funext a
  cases a <;> simp [oldLaw,old_map,renameLaw]

def project : Role (more s) → Role s
  | .fwd i => Fin.lastCases (motive:=fun _ => Role s) .top .fwd i
  | .rev i => Fin.lastCases (motive:=fun _ => Role s) .top .rev i
  | .top => .top
  | .bot => .bot

@[simp] theorem project_old (r : Role s) : project (old r) = r := by
  cases r <;> simp [old,project]

@[simp] theorem project_new : project (fresh s) = .top := by
  simp [fresh,project]

@[simp] theorem project_inv (r : Role (more s)) : project r.inv = (project r).inv := by
  cases r with
  | fwd i | rev i =>
    change Fin (s.roles+1) at i
    cases i using Fin.lastCases <;> simp [Role.inv,project]
  | _ => rfl

theorem equiv_rules (r w) (h : source (equivalence s) r w) :
    (r = fresh s ∨ r = (fresh s).inv) ∧ (w = [] ∨ w = [r.inv] ∨ w = [r,r]) := by
  obtain ⟨a,ha,z⟩ := h
  simp only [equivalence,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;>
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [fresh,backwards,Role.inv]

theorem base_safe {S} (g : Base t.roles S) :
    Base (reduce t).roles (fun r => S (project r)) := by
  obtain ⟨p,po⟩ := g.regular
  let U := source (reduce t).roles
  have unit : U (fresh s).inv [fresh s] ∧ U (fresh s) [(fresh s).inv] := by
    have mem : RoleLaw.incl [fresh s] (fresh s).inv ∈ (reduce t).roles :=
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨⟨_,mem,.inl ⟨rfl,rfl⟩⟩,⟨_,mem,.inr ⟨rfl,rfl⟩⟩⟩
  have same : Same U (fresh s) (fresh s).inv :=
    ⟨.next (.refl _) unit.1,.next (.refl _) unit.2⟩
  have eq (a : Role s) : project (rename (v:=more s) liftIndex a) = a :=
    by rw [← old_map,project_old]
  apply base_of_respects (p:=fun r => p (project r))
  · exact fun a => by rw [project_inv,po.inverse]
  · exact fun a => by rw [project_inv,g.simple.inverse]
  · exact g.top
  · exact g.bot
  · intro r hr
    rcases List.mem_append.mp hr with a|a
    · simp only [equivalence,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl <;> exact trivial
    · rw [old_law_map] at a
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp a
      exact rename_legal liftIndex (fun r => by rw [eq]) (g.apart _ hb)
  · intro r w hr
    rcases (source_append ..).mp hr with h|h
    · obtain ⟨i,u⟩ := equiv_rules r w h
      have k : project r = .top := by rcases i with rfl|rfl <;> simp <;> rfl
      have a : Same U r.inv r := by
        rcases i with rfl|rfl
        · exact ⟨same.2,same.1⟩
        · exact same
      refine ⟨?_,?_,fun b => False.elim (g.top (k ▸ b))⟩
      · intro b e
        rcases u with rfl|rfl|rfl <;> simp at e
        subst b
        simp only [project_inv,po.inverse,Nat.le_refl]
      · rcases u with rfl|rfl|rfl
        · exact .strict (by simp [Lower])
        · exact .left a (by simp [Lower])
        · exact .trans ⟨.refl _,.refl _⟩ ⟨.refl _,.refl _⟩
    · rw [old_law_map] at h
      exact transported liftIndex po g.simple (fun a => by rw [eq])
        (fun a => by rw [eq]) (fun _ _ h =>
          (source_append ..).mpr (.inr (by rw [old_law_map]; exact h))) h

theorem safe_expr {S} (c : Expr s) (g : safe S c) :
    safe (fun a => S (project a)) (translate c) := by
  induction c with
  | label a => exact nomatch a
  | modal k c ih => cases k <;> exact ih g
  | conj a b ih jh => exact ⟨ih g.1,jh g.2⟩
  | ge k r c ih => exact ⟨by simpa only [project_old] using g.1,ih g.2⟩
  | self => rw [translate,safe,project_old]; exact g
  | ex _ _ ih | neg _ ih => exact ih g
  | _ => exact trivial

theorem profile (h : Profile t) : Profile (reduce t) := by
  obtain ⟨S,g⟩ := h
  refine ⟨_,base_safe g.toBase,?_⟩
  intro a ha
  have roots : (reduce t).roots = (t.here ++ t.there ++
      (t.sub.map Prod.fst ++ t.sub.map Prod.snd)).map translate := by
    simp [Task.roots,reduce,List.map_map,Function.comp_def]
  rw [roots] at ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact safe_expr c (g.roots c (List.mem_append_left _ hc))

end ModalDL.Direct
