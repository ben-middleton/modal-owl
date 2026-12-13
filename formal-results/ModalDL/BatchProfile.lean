import ModalDL.BatchCorrect

/-! The disjoint union of private hierarchies remains regular. The
rank of each isolated built-in role can be chosen as zero. -/
namespace ModalDL.Lower
open DL Roles
variable {s : Sig}

def isolate (p : Role s → Nat) : Role s → Nat
  | .fwd a => p (.fwd a)
  | .rev a => p (.rev a)
  | _ => 0

theorem private_inv {r : Role s} (h : plainRole r) : plainRole r.inv :=
  by cases r <;> exact h

theorem rank_same (p : Role s → Nat) {r} (h : plainRole r) : isolate p r = p r :=
  by cases r <;> first | rfl | contradiction

theorem private_rule {rs : List (RoleLaw s)} (g : ∀ r ∈ rs, ordinaryLaw r)
    {a w} (e : source rs a w) : plainRole a ∧ ∀ c ∈ w, plainRole c := by
  obtain ⟨r,hr,h⟩ := e
  have ok := g _ hr
  cases r with
  | apart => contradiction
  | incl xs x =>
    have z : Orient Role.inv xs x a w := by
      cases x with
      | top => exact False.elim h
      | _ => exact h
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ok.2
    · refine ⟨private_inv ok.2.1,?_⟩
      intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      exact private_inv (ok.2.2 b (List.mem_reverse.mp hb))

theorem isolate_order {rs : List (RoleLaw s)} (g : ∀ r ∈ rs, ordinaryLaw r)
    {p} (h : Ordered Role.inv (source rs) p) : Ordered Role.inv (source rs) (isolate p) := by
  constructor
  · intro a
    cases a with
    | fwd i => exact h.inverse (.fwd i)
    | rev i => exact h.inverse (.rev i)
    | _ => rfl
  · intro a b e
    obtain ⟨pb,pa⟩ := private_rule g e
    rw [rank_same p pb,rank_same p (pa _ (List.mem_cons_self ..))]
    exact h.unit _ _ e
  · intro a w e
    obtain ⟨pa,hp⟩ := private_rule g e
    have low {u} (l : Lower p a u) (f : ∀ b ∈ u, plainRole b) : Lower (isolate p) a u := by
      intro b hb
      rw [rank_same p pa,rank_same p (f b hb)]
      exact l b hb
    cases h.form _ _ e with
    | strict l => exact .strict (low l hp)
    | left a l => exact .left a (low l (fun _ hb => hp _ (List.mem_cons_of_mem _ hb)))
    | right a l => exact .right a (low l (fun _ hb => hp _ (List.mem_append_left _ hb)))
    | trans a b => exact .trans a b

namespace Batch
variable (b : Batch)

noncomputable def assign {Y : Type} (f : ∀ i, R (b.item i).sig → Y) (default : Y) : R b.sig → Y :=
  fun r => b.store (K:=fun i => R (b.item i).sig) (fun _ => Fin.val) f default r.val

theorem assigned {Y : Type} (f : ∀ i, R (b.item i).sig → Y) (default : Y)
    (i) (a : R (b.item i).sig) : b.assign f default ((b.symbols i).prop a) = f i a :=
  b.lookup (K:=fun i => R (b.item i).sig) (fun _ => Fin.val)
    f default (fun _ _ _ h => Fin.ext h) i a

noncomputable def valuation {Y : Type} (f : ∀ i, Role (b.item i).sig → Y)
    (fallback : Y) : Role b.sig → Y
  | .fwd r | .rev r => b.assign (fun i a => f i (.fwd a)) fallback r
  | _ => fallback

theorem val_inv {Y : Type} (f : ∀ i, Role (b.item i).sig → Y) (fallback : Y)
    (a) : b.valuation f fallback (Role.inv a) = b.valuation f fallback a :=
  by cases a <;> rfl

variable {b} (S : ∀ i, Role (b.item i).sig → Prop) (h : ∀ i, (b.item i).Certificate (S i))

include h
theorem certified (i) (a : Role (b.item i).sig) :
    b.valuation S False (rename (b.symbols i).prop a) ↔ S i a := by
  cases a with
  | top => exact iff_of_false id (h i).top
  | bot => exact iff_of_false id (h i).bot
  | fwd r => simp only [rename,valuation,b.assigned]
  | rev r =>
    simp only [rename,valuation,b.assigned]
    exact ((h i).simple.inverse (.fwd r)).symm

theorem base : Base b.ontology.input.roles (b.valuation S False) := by
  let p i := Classical.choose (h i).regular
  have ord (i) : Ordered Role.inv (source (b.item i).roles) (p i) := Classical.choose_spec (h i).regular
  let q := b.valuation (fun i => isolate (p i)) 0
  have rank (i) (a : Role (b.item i).sig) :
      q (rename (b.symbols i).prop a) = isolate (p i) a := by
    cases a with
    | fwd => simp only [q,rename,valuation,b.assigned]
    | rev r =>
      simp only [q,rename,valuation,b.assigned,isolate]
      exact ((ord i).inverse (.fwd r)).symm
    | _ => rfl
  apply base_of_respects (p:=q) (b.val_inv _ _)
    (fun r => iff_of_eq (b.val_inv S False r)) id id
  · intro r hr
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp g
    exact rename_legal (b.symbols i).prop (certified S h i) ((h i).apart _ ha)
  · intro r w e
    obtain ⟨a,ha,hw⟩ := e
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    exact transported (b.symbols i).prop (isolate_order (h i).ordinary (ord i))
      (h i).simple (rank i) (certified S h i)
      (fun _ _ ⟨k,hk,g⟩ => ⟨_,b.in_rules i k hk,g⟩) ⟨_,hi,hw⟩

theorem gate_safe (i) (p) (g : p ∈ b.gates i) :
    safe (b.valuation S False) p.1 ∧ safe (b.valuation S False) p.2 := by
  have good := (b.symbols i).safe (certified S h i)
  rcases List.mem_append.mp g with e|e
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;>
      simp [safe,G,H,Term.only,good _ (h i).goal]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
    exact ⟨⟨trivial,good _ ((h i).sub a ha).1⟩,good _ ((h i).sub a ha).2⟩

theorem cert : Roles.Valid b.ontology.input (b.valuation S False) := by
  refine ⟨base S h,?_⟩
  intro c hc
  simp only [Task.roots,ontology,List.nil_append,List.map_nil,List.append_nil,List.mem_append] at hc
  rcases hc with e|e
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp hp
    exact (gate_safe S h i _ g).1
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp hp
    exact (gate_safe S h i _ g).2

omit h in
theorem profile (g : b.valid) : Profile b.ontology.input := by
  exact ⟨_,cert (fun i => Classical.choose (g i)) (fun i => Classical.choose_spec (g i))⟩

end Batch
end ModalDL.Lower
