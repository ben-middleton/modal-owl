import ModalDL.Demand.Probe

/-! A work list grows when a previously uncovered vector is discovered.
Between restarts, each discovery spends one unit of reserve large enough
to pay for testing all its positive bits. -/
namespace ModalDL.Demand
open DL

variable {n m : Nat} {p : Problem n m} {v : Plan n m}
  {pool used : Types m} {q : Need n m} {check : Check n m}

scoped instance : DecidableEq (Bits m) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext,fun e i => congrFun e i⟩

def children (n : Nat) (t : Bits m) := ((List.finRange m).filter t).map (Need.other (n:=n) t)

theorem child_count (n) (t : Bits m) : (children n t).length ≤ m := by
  rw [children,List.length_map]
  simpa using List.length_filter_le t (List.finRange m)

theorem active_start (v : Plan n m) (q) : active v [] q ↔ q ∈ roots v := by
  cases q <;> simp [active]

theorem active_step (v : Plan n m) (used) (q) (t) :
    active v (t::used) q ↔ q ∈ children n t ∨ active v used q := by
  cases q <;> simp [active,children]
  case other u i =>
    by_cases e : u=t
    · simp [e]
    · simp [e,Ne.symm e]

structure Progress (p : Problem n m) (v : Plan n m) (pool used : Types m)
    (jobs : List (Need n m)) : Prop where
  live : ∀ t ∈ used, t ∈ pool
  pending : ∀ q ∈ jobs, active v used q
  done : ∀ q, active v used q → q ∈ jobs ∨ feasible p v pool used q .narrow

variable {jobs : List (Need n m)}

theorem Progress.start : Progress p v pool [] (roots v) :=
  ⟨by simp,fun q => (active_start ..).mpr,fun q h => .inl ((active_start ..).mp h)⟩

theorem Progress.pop (h : Progress p v pool used (q::jobs))
    (ok : feasible p v pool used q .narrow) : Progress p v pool used jobs := by
  refine ⟨h.live,fun r g => h.pending r (List.mem_cons_of_mem _ g),?_⟩
  intro r hr
  rcases h.done r hr with a|a
  · rcases List.mem_cons.mp a with rfl|a
    · exact .inr ok
    · exact .inl a
  · exact .inr a

theorem Progress.admitType (h : Progress p v pool used jobs) {t} (live : t ∈ pool) :
    Progress p v pool (t::used) (children n t ++ jobs) := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact live
    · exact h.live u hu
  · intro r g
    exact (active_step ..).mpr ((List.mem_append.mp g).imp id (h.pending r))
  · intro r hr
    rcases (active_step ..).mp hr with g|g
    · exact .inl (List.mem_append_left _ g)
    · exact (h.done r g).imp (List.mem_append_right _)
        (fun e => narrow_mono e (fun _ => List.mem_cons_of_mem _))

inductive Verdict (m : Nat)
  | success
  | failure
  | exclude (t : Bits m)

def reject : Need n m → Verdict m
  | .other t _ => .exclude t
  | _ => .failure

def Sound (p : Problem n m) (v : Plan n m) (pool : Types m) : Verdict m → Prop
  | .success => Possible p v pool
  | .failure => ¬Possible p v pool
  | .exclude t => t ∈ pool ∧ (Possible p v (pool.erase t) ↔ Possible p v pool)

theorem reject_correct (h : Progress p v pool used (q::jobs))
    (bad : ¬feasible p v pool used q .broad) : Sound p v pool (reject q) := by
  have impossible {X} (g : valid p v X q) (k : ∀ t, X t → t ∈ pool) : False := by
    obtain ⟨s,b,w,c⟩ := g
    exact bad ⟨s,b,w,fun x hx => k _ (c x hx),trivial⟩
  have a := h.pending q (List.mem_cons_self ..)
  cases q with
  | other t i =>
    refine ⟨h.live t a.1,?_,?_⟩
    · rintro ⟨X,g,c⟩
      exact ⟨X,g,fun u e => List.mem_of_mem_erase (c u e)⟩
    · rintro ⟨X,g,c⟩
      refine ⟨X,g,fun u e => (List.mem_erase_of_ne ?_).mpr (c u e)⟩
      rintro rfl
      exact impossible (g.2 _ e i a.2) c
  | _ =>
    rintro ⟨X,g,c⟩
    exact impossible (g.1 _ a) c

theorem fewer {A : Type} {r s : A → Bool} {a : A} {xs : List A}
    (sub : ∀ x, r x=true → s x=true) (h : a ∈ xs) (gone : r a=false) (was : s a=true) :
    (xs.filter r).length < (xs.filter s).length := by
  have eq : (xs.filter s).filter r = xs.filter r := by
    rw [List.filter_filter]
    have z : (fun x => r x && s x) = r := by
      funext x
      cases e : r x <;> simp [*,sub]
    rw [z]
  have le : (xs.filter r).Sublist (xs.filter s) := eq ▸ List.filter_sublist
  have ne : xs.filter r ≠ xs.filter s := by
    intro b
    have y : a ∈ xs.filter r := by rw [b]; exact List.mem_filter.mpr ⟨h,was⟩
    exact Bool.noConfusion (gone.symm.trans (List.mem_filter.mp y).2)
  exact Nat.lt_of_le_of_ne le.length_le (fun b => ne (le.eq_of_length b))

def reserve (pool used : Types m) := (pool.filter fun t => decide (t ∉ used)).length

theorem dwindles {t} (h : t ∈ pool) (k : t ∉ used) :
    reserve pool (t::used) < reserve pool used := by
  apply fewer _ h (by simp) (by simp [k])
  simp

def cost (pool used : Types m) (jobs : List (Need n m)) :=
  reserve pool used * (m+1) + jobs.length

def phase (check : Check n m) (v : Plan n m) (pool : Types m) :
    Nat → Types m → List (Need n m) → Verdict m
  | 0, _, _ => .failure
  | _+1, _, [] => .success
  | fuel+1, used, q::qs =>
    let run := check v pool used q
    if run .narrow then phase check v pool fuel used qs
    else if run .broad then
      let t := pick run
      phase check v pool fuel (t::used) (children n t ++ q::qs)
    else reject q

theorem phase_correct (ok : Correct p check) {fuel}
    (h : Progress p v pool used jobs) (enough : cost pool used jobs < fuel) :
    Sound p v pool (phase check v pool fuel used jobs) := by
  induction fuel generalizing used jobs with
  | zero => omega
  | succ fuel ih =>
    cases jobs with
    | nil =>
      exact finish (fun q g => (h.done q g).resolve_left (by simp))
    | cons q qs =>
      simp only [phase]
      split
      · rename_i a
        apply ih (h.pop ((ok ..).mp a))
        simp [cost] at enough ⊢
        omega
      · rename_i a
        split
        · rename_i b
          obtain ⟨g,k⟩ := pick_spec ok b (Bool.eq_false_iff.mpr a)
          apply ih (h.admitType g)
          have t := Nat.mul_le_mul_right (m+1) (dwindles g k)
          rw [Nat.succ_mul] at t
          have := child_count n (pick (check v pool used q))
          simp only [cost,List.length_cons,List.length_append] at enough ⊢
          omega
        · rename_i b
          exact reject_correct h (fun e => b ((ok ..).mpr e))

end ModalDL.Demand
