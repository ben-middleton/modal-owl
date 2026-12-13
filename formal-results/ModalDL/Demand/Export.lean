import ModalDL.Demand.Profile

/-! Regard a local test as a modal-free task, with even atoms for the
original predicates and odd atoms for the labels. Both nonemptiness lists
are required in one world. -/
namespace ModalDL.Export
open DL Roles
variable {s : Sig} {m : Nat} {d : DataMap} {S : Role s → Prop}

def term : Plain s m → Expr s
  | .top => .top
  | .atom i => .atom (2*i)
  | .label i => .atom (2*i.val+1)
  | .nom a => .nom a
  | .data t => .data t
  | .self r => .self r
  | .ge k r c => .ge k r (term c)
  | .neg c => .neg (term c)
  | .conj c e => .conj (term c) (term e)
  | .ex r c => .ex r (term c)
  | .modal a _ => nomatch a

theorem safe_term (c : Plain s m) (g : safe S c) : safe S (term c) := by
  induction c with
  | neg _ ih | ex _ _ ih => exact ih g
  | conj _ _ ih jh => exact ⟨ih g.1,jh g.2⟩
  | ge _ _ _ ih => exact ⟨g.1,ih g.2⟩
  | modal k => nomatch k
  | label _ => trivial
  | _ => exact g

def merge {C} (t : Task s C) : Task s C :=
  {t with here:=t.here ++ t.there,there:=[]}

def encode (t : Task s (Plain s m)) : Input s := (merge t).map term

theorem profile {t : Task s (Plain s m)} (g : Profile t) : Profile (encode t) := by
  obtain ⟨S,h⟩ := g
  refine ⟨S,h.toBase,?_⟩
  intro c hc
  simp only [encode,Task.map_roots,List.mem_map] at hc
  obtain ⟨a,ha,rfl⟩ := hc
  exact safe_term a (h.roots a (by simpa [merge,Task.roots] using ha))

noncomputable def marked (m : Nat) (l : Local s d) : Marked s d m := by
  classical
  exact ⟨{l with atom:=fun i => l.atom (2*i)},fun x i => decide (l.atom (2*i.val+1) x)⟩

def singleton (l : Marked s d m) : Frame s d where
  World := Unit
  loc _ := {l.loc with atom := fun i x => if i%2=0 then l.loc.atom (i/2) x else
    ∃ j, i/2=j.val ∧ l.bits x j=true}
  ID := l.loc.Obj
  id _ x := x
  inj _ _ _ := id
  rigid _ _ _ := rfl
  point := ()

theorem backward (f : Frame s d) (w) (c : Plain s m) (x) :
    view f w (term c) x ↔ plain (marked m (f.loc w)) c x := by
  induction c generalizing x with
  | modal k => nomatch k
  | label i => simp [term,view,eval,plain,marked]
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ _ ih => exact exists_congr fun _ => and_congr Iff.rfl (ih _)
  | ge k _ _ ih =>
    simp only [view,term,eval,plain]
    exact ⟨count_mono (fun _ h => ⟨h.1,(ih _).mp h.2⟩),
      count_mono (fun _ h => ⟨h.1,(ih _).mpr h.2⟩)⟩
  | _ => exact Iff.rfl

theorem forward (l : Marked s d m) (c : Plain s m) (x) :
    view (singleton l) () (term c) x ↔ plain l c x := by
  induction c generalizing x with
  | modal k => nomatch k
  | atom i => simp [view,term,eval,singleton,plain]
  | label i =>
    simp [view,term,eval,singleton,plain,show (2*i.val+1)/2=i.val by omega,← Fin.ext_iff]
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ _ ih => exact exists_congr fun _ => and_congr Iff.rfl (ih _)
  | ge k _ _ ih =>
    simp only [view,term,eval,plain]
    exact ⟨count_mono (fun _ h => ⟨h.1,(ih _).mp h.2⟩),
      count_mono (fun _ h => ⟨h.1,(ih _).mpr h.2⟩)⟩
  | _ => exact Iff.rfl

theorem encode_iff (t : Task s (Plain s m)) (d : DataMap) :
    Holds (encode t) d ↔ Ordinary t d := by
  constructor
  · rintro ⟨f,⟨h,a⟩,_⟩
    let l := marked m (f.loc f.point)
    have g := (map_laws (merge t) (f.loc f.point) (plain l) term (view f f.point)
      (fun c _ => backward f f.point c)).mp (h f.point)
    have k := (map_req (merge t).here (plain l) term (view f f.point)
      (fun c _ => backward f f.point c)).mp a
    exact ⟨l,⟨g.roles,g.datas,g.sub,g.keys⟩,fun _ e => k _ (List.mem_append_left _ e),
      fun _ e => k _ (List.mem_append_right _ e)⟩
  · rintro ⟨l,h,a,b⟩
    have g := (map_laws (merge t) l.loc (plain l) term (view (singleton l) ())
      (fun c _ => forward l c)).mpr ⟨h.roles,h.datas,h.sub,h.keys⟩
    refine ⟨singleton l,⟨fun _ => ⟨g.roles,g.datas,g.sub,g.keys⟩,
      (map_req (merge t).here (plain l) term (view (singleton l) ())
        (fun c _ => forward l c)).mpr ?_⟩,(),?_⟩
    · intro c e
      exact (List.mem_append.mp e).elim (a _) (b _)
    · simp [encode,merge,DL.Task.map,Required]

end ModalDL.Export
